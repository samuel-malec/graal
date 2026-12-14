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

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.meta.AnalysisField;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.graal.pointsto.sideeffects.KillSetTable;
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
 * Translates the kill sets of a {@link KillSetTable} into Graal {@link LocationIdentity locations}
 * for the calls in compiled code. A call kills the union of the kill sets of its possible targets.
 * In addition, every narrowed call kills the VM state that a safepoint in a callee may change (see
 * {@link SideEffectAnalysisFeature}).
 */
final class KillSets {
    private KillSetTable table;
    /** The location of each field in the image. A field that is not in the image is never written. */
    private final Map<AnalysisField, LocationIdentity> fields = new HashMap<>();
    /** The VM state every narrowed call kills. */
    private final List<LocationIdentity> vmState = new ArrayList<>();

    void setTable(KillSetTable kills) {
        this.table = kills;
    }

    /** Creates the locations of the fields in the image and collects the VM state. */
    void useImage(HostedUniverse universe) {
        HostedField sessionState = null;
        for (HostedField field : universe.getFields()) {
            fields.put(field.getWrapped(), new FieldLocationIdentity(field));
            if (field.getName().equals("state") && field.getDeclaringClass().toJavaName(true).equals("jdk.internal.foreign.MemorySessionImpl")) {
                sessionState = field;
            }
        }
        // The locations killed by a safepoint (see SafepointSnippets).
        vmState.addAll(List.of(SubstrateAllocationSnippets.GC_LOCATIONS));
        vmState.add(SafepointCheckCounter.getLocationIdentity());
        if (sessionState != null) {
            vmState.add(new FieldLocationIdentity(sessionState));
        }
    }

    /** The locations every narrowed call kills in addition to those written by its callees. */
    List<LocationIdentity> killedByEveryCall() {
        return vmState;
    }

    /** The locations a call may write: the union of the kill sets of its possible targets, or null for any location. */
    LocationIdentity[] killsOf(MethodCallTargetNode target) {
        return killsOf(target, false);
    }

    /**
     * The locations a call may write if no other thread can reference its receiver yet: the union of
     * the second kill sets of its possible targets ({@link KillSetTable#unpublishedWrites}), or null
     * for any location, including if one of the targets has no second kill set.
     */
    LocationIdentity[] unpublishedKillsOf(MethodCallTargetNode target) {
        return killsOf(target, true);
    }

    /** Whether every possible target of a call keeps its receiver unpublished, that is, has a second kill set. */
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

    /** The possible targets of a call: the target of a direct call, the implementations of an indirect one. */
    private static HostedMethod[] callees(MethodCallTargetNode target) {
        HostedMethod method = (HostedMethod) target.targetMethod();
        return target.invokeKind().isDirect() ? new HostedMethod[]{method} : method.getImplementations();
    }

    private LocationIdentity[] killsOf(MethodCallTargetNode target, boolean unpublished) {
        HostedMethod[] callees = callees(target);
        if (callees.length == 0) {
            return null;
        }
        List<LocationIdentity> all = new ArrayList<>();
        for (HostedMethod callee : callees) {
            AnalysisMethod method = callee.getWrapped();
            Object[] writes = table == null ? null : unpublished ? table.unpublishedWrites(method) : table.writes(method);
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

    /** The Graal locations of a kill set location: a field, the elements of an array kind, or another location; null for any location. */
    private List<LocationIdentity> locations(Object written) {
        if (written instanceof AnalysisField field) {
            LocationIdentity location = fields.get(field);
            return location == null ? List.of() : List.of(location);
        }
        if (written instanceof JavaKind kind) {
            // Byte also stands for boolean arrays.
            return kind == JavaKind.Byte ? List.of(NamedLocationIdentity.getArrayLocation(JavaKind.Byte), NamedLocationIdentity.getArrayLocation(JavaKind.Boolean))
                            : List.of(NamedLocationIdentity.getArrayLocation(kind));
        }
        if (written instanceof LocationIdentity location) {
            if (location.isInit()) {
                // A callee initializes and publishes what it allocates before returning; see SideEffectAnalysisFeature.
                return List.of();
            }
            return List.of(location);
        }
        return null;
    }
}
