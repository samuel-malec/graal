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
package com.oracle.graal.pointsto.sideeffects;

import java.util.HashSet;
import java.util.Set;
import java.util.TreeSet;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.meta.AnalysisField;
import com.oracle.graal.pointsto.meta.AnalysisMethod;

import jdk.vm.ci.meta.JavaKind;

/**
 * The memory side effects of one method itself, without those of its callees.
 */
final class MethodSummary {
    final AnalysisMethod method;
    /** Whether the summary was built from the method's graph. */
    boolean hasGraph;
    boolean allocates;
    /**
     * Whether the method contains an effect that forces its kill set to be
     * {@link LocationIdentity#any() any}: a synchronizing operation, a call without a target, or a
     * memory effect without a named location.
     */
    boolean killsAny;
    /**
     * Descriptions of the effects that set {@link #killsAny}, such as {@code "volatile C.f"} or
     * {@code "sync NodeClassName"}. Only kept when unpublished receivers are tracked, where
     * {@link StackTraceRules} refer to them; null otherwise.
     */
    Set<String> killsAnyReasons;
    /** The fields ({@link AnalysisField}), array kinds ({@link JavaKind}) and other locations ({@link LocationIdentity}) written. */
    final Set<Object> writes = new HashSet<>();
    /** All targets the analysis considers possible for the method's calls. */
    final Set<AnalysisMethod> callees = new HashSet<>();

    /*
     * The following fields are only used when unpublished receivers are tracked (see
     * UnpublishedReceiverKillSets), and only for instance methods.
     */

    /** Whether the method kills any for a reason other than a monitor operation on its own receiver. */
    boolean killsAnyOtherwise;
    /** Whether the receiver may become visible to other code ({@link ObjectUses}). */
    boolean receiverEscapes;
    /** The kinds of uses through which the receiver may become visible to other code. */
    Set<String> receiverEscapeKinds;
    /** The targets of the calls on the method's own receiver. */
    final Set<AnalysisMethod> receiverCallees;
    /** The targets of all other calls. A method can be in both sets. */
    final Set<AnalysisMethod> otherCallees;
    /** Temporary: the call sites (as the type flows identify them) of the calls on the receiver, and of all others. */
    final Set<SideEffectSummaries.CallSite> receiverCallSites;
    final Set<SideEffectSummaries.CallSite> otherCallSites;

    MethodSummary(AnalysisMethod method, boolean trackReceiver) {
        this.method = method;
        boolean receiver = trackReceiver && !method.isStatic();
        this.receiverCallees = receiver ? new HashSet<>() : Set.of();
        this.otherCallees = receiver ? new HashSet<>() : Set.of();
        this.receiverCallSites = receiver ? new HashSet<>() : null;
        this.otherCallSites = receiver ? new HashSet<>() : null;
    }

    /** Whether the calls of this method are split into calls on its receiver and other calls. */
    boolean tracksReceiver() {
        return receiverCallSites != null;
    }

    /** Records an effect that forces a kill set of {@code any}; {@code reason} is null if reasons are not kept. */
    void killAny(String reason) {
        killsAnyOtherwise = true;
        addReason(reason);
    }

    /**
     * Records a monitor operation on the method's own receiver. It forces a kill set of {@code any}
     * only while other threads may reference the receiver.
     */
    void killAnyOnReceiver(String reason) {
        addReason(reason);
    }

    private void addReason(String reason) {
        killsAny = true;
        if (reason != null) {
            if (killsAnyReasons == null) {
                killsAnyReasons = new TreeSet<>();
            }
            killsAnyReasons.add(reason);
        }
    }

    void addReceiverEscape(String kind) {
        receiverEscapes = true;
        if (receiverEscapeKinds == null) {
            receiverEscapeKinds = new TreeSet<>();
        }
        receiverEscapeKinds.add(kind);
    }
}
