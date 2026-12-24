/*
 * Copyright (c) 2026, 2026, Oracle and/or its affiliates. All rights reserved.
 * DO NOT ALTER OR REMOVE COPYRIGHT NOTICES OR THIS FILE HEADER.
 *
 * This code is free software; you can redistribute it and/or modify it
 * under the terms of the GNU General Public License version 2 only, as
 * published by the Free Software Foundation.  Oracle designates this
 * particular file as subject to the "Classpath" exception as provided
 * by Oracle in the LICENSE file that accompanied this code.
 *
 * This code is distributed in the hope that it will be useful, but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
 * FITNESS FOR A PARTICULAR PURPOSE.  See the GNU General Public License
 * version 2 for more details (a copy is included in the LICENSE file that
 * accompanied this code).
 *
 * You should have received a copy of the GNU General Public License version
 * 2 along with this work; if not, write to the Free Software Foundation,
 * Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301 USA.
 *
 * Please contact Oracle, 500 Oracle Parkway, Redwood Shores, CA 94065 USA
 * or visit www.oracle.com if you need additional information or have any
 * questions.
 */
package com.oracle.svm.hosted.sideeffects;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.export.KillSetTable;
import com.oracle.graal.pointsto.export.PointsToExport;
import com.oracle.graal.pointsto.meta.AnalysisField;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.svm.core.graal.snippets.SubstrateAllocationSnippets;
import com.oracle.svm.core.thread.SafepointCheckCounter;
import com.oracle.svm.hosted.meta.HostedField;
import com.oracle.svm.hosted.meta.HostedMethod;
import com.oracle.svm.hosted.meta.HostedUniverse;

import jdk.graal.compiler.nodes.FieldLocationIdentity;
import jdk.graal.compiler.nodes.NamedLocationIdentity;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.vm.ci.meta.JavaKind;

/**
 * Turns the kill sets ({@link KillSetTable}: what each method may write, including through its
 * callees) into Graal locations. A call kills the union of what its possible callees may write.
 * <p>
 * Every narrowed call also kills the VM state that a safepoint in a callee may change, as Native
 * Image's own safepoints do; see {@link SideEffectAnalysisFeature}.
 */
final class KillSets {
    private final String program;
    private final boolean vm;
    private final boolean platform;
    /** What each method may write; null until {@link #read}. */
    private KillSetTable table;
    /** Methods claimed to write nothing (test only), whatever the table says. */
    private final Set<AnalysisMethod> claimedNothing = ConcurrentHashMap.newKeySet();
    /** The Graal locations of each field of the image; a field not in the image is not here, and kills nothing. */
    private final Map<AnalysisField, List<LocationIdentity>> fields = new HashMap<>();
    /** The VM state every narrowed call kills. */
    private final List<LocationIdentity> vmState = new ArrayList<>();
    /**
     * Upper bound, never sound: every call kills only {@link #killedByEveryCall()}, whatever its
     * callees write.
     */
    private boolean writeNothing;

    /**
     * @param vm whether narrowed calls kill the VM state and the VM locations a callee writes (off
     *            only for testing)
     * @param platform whether calls kill the JDK and VM fields their callees write (off only for
     *            testing)
     */
    KillSets(String program, boolean vm, boolean platform) {
        this.program = program;
        this.vm = vm;
        this.platform = platform;
    }

    /** Takes the kill sets worked out after the analysis. */
    void read(KillSetTable kills) {
        this.table = kills;
    }

    /**
     * Upper bound for a measurement, never sound: no call writes a field or an array, only the VM's
     * state that every narrowed call kills stays. Counts what the kill sets could free at most, and
     * needs no facts and no kill sets. The image may be wrong and must not be run.
     */
    void writeNothing() {
        writeNothing = true;
    }

    /** Test only: claims that a method writes nothing, so a wrong answer shows in the program's output. */
    void claimWritesNothing(AnalysisMethod method) {
        claimedNothing.add(method);
    }

    /**
     * The kill sets, by analysis method, for other analyses to use; null before {@link #read}, and
     * for the upper bound of {@link #writeNothing}, which is never sound.
     */
    KillSetTable table() {
        return writeNothing ? null : table;
    }

    /** Number of methods with kill sets, {@code any} included. */
    long methodsWithFacts() {
        return table == null ? 0 : table.size();
    }

    /** Measurement only: whether a call to this method may write anything (its kill set is {@code any}, or it has no facts). */
    boolean writesAnything(AnalysisMethod method) {
        return table == null || table.writes(method) == null;
    }

    /** Measurement only: a method's index in blockers.txt, -1 if it has no facts. */
    int indexOf(AnalysisMethod method) {
        return table == null ? -1 : table.indexOf(method);
    }

    /** Measurement only: blockers.txt's lines (see {@link KillSetTable#blockerLines}); call after {@link #read}. */
    List<String> blockerLines() {
        return table.blockerLines();
    }

    /** Makes the Graal locations of the image's fields and collects the VM state. */
    void useImage(HostedUniverse universe) {
        HostedField sessionState = null;
        for (HostedField field : universe.getFields()) {
            boolean killed = platform || PointsToExport.isProgramClass(field.getDeclaringClass().toJavaName(true), program);
            fields.put(field.getWrapped(), killed ? List.of(new FieldLocationIdentity(field)) : List.of());
            if (field.getName().equals("state") && field.getDeclaringClass().toJavaName(true).equals("jdk.internal.foreign.MemorySessionImpl")) {
                sessionState = field;
            }
        }
        // What Native Image's safepoint kills (SafepointSnippets).
        vmState.addAll(List.of(SubstrateAllocationSnippets.GC_LOCATIONS));
        vmState.add(SafepointCheckCounter.getLocationIdentity());
        if (sessionState != null) {
            vmState.add(new FieldLocationIdentity(sessionState));
        }
    }

    /** What every narrowed call kills in addition to its callees' writes: the VM state (unless disabled for testing). */
    List<LocationIdentity> killedByEveryCall() {
        return vm ? vmState : List.of();
    }

    /** Whether a location is part of the VM state every narrowed call kills. */
    boolean isVMState(LocationIdentity location) {
        return vmState.contains(location);
    }

    /**
     * What a call may write: the union of the kill sets of all its possible targets, or null for
     * anything.
     */
    LocationIdentity[] killsOf(MethodCallTargetNode target) {
        return killsOf(target, false);
    }

    /**
     * Exception model: what a call may write when no other thread can see its receiver yet, the
     * union of the second kill sets of all its possible targets ({@link KillSetTable#unpublishedWrites}),
     * or null for anything (also when one of them has none).
     */
    LocationIdentity[] unpublishedKillsOf(MethodCallTargetNode target) {
        return killsOf(target, true);
    }

    /** Exception model: whether every possible target of a call keeps its receiver unpublished (has a second kill set). */
    boolean keepsReceiverUnpublished(MethodCallTargetNode target) {
        HostedMethod[] callees = callees(target);
        if (table == null || callees.length == 0) {
            return false;
        }
        for (HostedMethod callee : callees) {
            if (!table.keepsReceiverUnpublished(callee.getWrapped())) {
                return false;
            }
        }
        return true;
    }

    /** A call's possible targets: the target of a direct call, the implementations of an indirect one. */
    private static HostedMethod[] callees(MethodCallTargetNode target) {
        HostedMethod method = (HostedMethod) target.targetMethod();
        return target.invokeKind().isDirect() ? new HostedMethod[]{method} : method.getImplementations();
    }

    private LocationIdentity[] killsOf(MethodCallTargetNode target, boolean unpublished) {
        if (writeNothing) {
            return new LocationIdentity[0];
        }
        HostedMethod[] callees = callees(target);
        if (callees.length == 0) {
            return null;
        }
        List<LocationIdentity> all = new ArrayList<>();
        for (HostedMethod callee : callees) {
            AnalysisMethod analysed = callee.getWrapped();
            if (claimedNothing.contains(analysed)) {
                continue;
            }
            Object[] writes = table == null ? null : unpublished ? table.unpublishedWrites(analysed) : table.writes(analysed);
            if (writes == null) {
                return null;
            }
            for (Object written : writes) {
                List<LocationIdentity> locations = locations(written);
                if (locations == null) {
                    return null;
                }
                all.addAll(locations);
            }
        }
        return all.toArray(new LocationIdentity[0]);
    }

    /** The Graal locations for a location of the kill sets: a field, the elements of an array kind, or a VM location; null for anything. */
    private List<LocationIdentity> locations(Object written) {
        if (written instanceof AnalysisField field) {
            return fields.getOrDefault(field, List.of()); // not in the image, so nothing to kill (or the platform-field kill is disabled for testing)
        }
        if (written instanceof JavaKind kind) {
            // Byte stands for boolean arrays too.
            return kind == JavaKind.Byte ? List.of(NamedLocationIdentity.getArrayLocation(JavaKind.Byte), NamedLocationIdentity.getArrayLocation(JavaKind.Boolean))
                            : List.of(NamedLocationIdentity.getArrayLocation(kind));
        }
        if (written instanceof LocationIdentity location) {
            if (location.isInit()) {
                return List.of(); // the callee initializes what it allocates itself; see SideEffectAnalysisFeature
            }
            return vm ? List.of(location) : List.of();
        }
        return null;
    }
}
