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
import java.util.List;
import java.util.Optional;
import java.util.function.Predicate;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.sideeffects.ObjectUses;

import jdk.graal.compiler.core.common.cfg.CFGLoop;
import jdk.graal.compiler.debug.CounterKey;
import jdk.graal.compiler.debug.DebugContext;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.CallTargetNode;
import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.GraphState;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.InvokeWithExceptionNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.ValuePhiNode;
import jdk.graal.compiler.nodes.VirtualState;
import jdk.graal.compiler.nodes.cfg.ControlFlowGraph;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.graal.compiler.nodes.java.ExceptionObjectNode;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.graal.compiler.nodes.java.NewInstanceNode;
import jdk.graal.compiler.nodes.util.GraphUtil;
import jdk.graal.compiler.nodes.virtual.AllocatedObjectNode;
import jdk.graal.compiler.nodes.virtual.CommitAllocationNode;
import jdk.graal.compiler.nodes.virtual.VirtualInstanceNode;
import jdk.graal.compiler.nodes.virtual.VirtualObjectNode;
import jdk.graal.compiler.phases.Phase;
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.ResolvedJavaType;

/**
 * Restricts the memory each call may write to the kill sets of its possible targets, and does the
 * same for the entry of the call's exception handler. Runs after Native Image's inliners, so inlined
 * code is included: a call's kill set depends only on its targets.
 * <p>
 * If unpublished receivers are tracked, a call whose receiver no other thread can reference yet uses
 * the second kill sets of its targets ({@link KillSets#unpublishedKillsOf}). This applies to every
 * constructor call, and to a call on an object allocated in the same graph if
 * {@link #reasonReceiverMayBeVisible} finds no reason against it. Native Image's inliners have
 * already run partial escape analysis, so such an object is either a {@link NewInstanceNode} or an
 * {@link AllocatedObjectNode} of a {@link CommitAllocationNode}.
 */
final class ApplySideEffectAnalysisPhase extends Phase {

    private static final CounterKey NARROWED_CALLS = DebugContext.counter("SideEffectAnalysis_NarrowedCalls");
    private static final CounterKey UNPUBLISHED_CONSTRUCTOR_CALLS = DebugContext.counter("SideEffectAnalysis_UnpublishedConstructorCalls");
    private static final CounterKey UNPUBLISHED_RECEIVER_CALLS = DebugContext.counter("SideEffectAnalysis_UnpublishedReceiverCalls");
    private static final CounterKey VISIBLE_NEW_RECEIVER_CALLS = DebugContext.counter("SideEffectAnalysis_VisibleNewReceiverCalls");

    private final KillSets killSets;
    /** The methods in which calls are narrowed. */
    private final Predicate<ResolvedJavaMethod> narrowsIn;
    private final boolean unpublishedReceivers;

    ApplySideEffectAnalysisPhase(KillSets killSets, Predicate<ResolvedJavaMethod> narrowsIn, boolean unpublishedReceivers) {
        this.killSets = killSets;
        this.narrowsIn = narrowsIn;
        this.unpublishedReceivers = unpublishedReceivers;
    }

    @Override
    public Optional<NotApplicable> notApplicableTo(GraphState graphState) {
        return ALWAYS_APPLICABLE;
    }

    @Override
    protected void run(StructuredGraph graph) {
        if (!narrowsIn.test(graph.method())) {
            return;
        }
        DebugContext debug = graph.getDebug();
        ControlFlow controlFlow = new ControlFlow(graph);
        for (Node node : graph.getNodes()) {
            if (node instanceof Invoke invoke && invoke.callTarget() instanceof MethodCallTargetNode target) {
                LocationIdentity[] locations = unpublishedReceivers ? unpublishedKills(invoke, target, controlFlow, debug) : null;
                if (locations == null) {
                    locations = killSets.killsOf(target);
                }
                if (locations != null) {
                    narrow(invoke, locations);
                    NARROWED_CALLS.increment(debug);
                }
            }
        }
    }

    /** The control flow graph with loops and dominators, computed on first use. */
    private static final class ControlFlow {
        private final StructuredGraph graph;
        private ControlFlowGraph cfg;

        ControlFlow(StructuredGraph graph) {
            this.graph = graph;
        }

        ControlFlowGraph get() {
            if (cfg == null) {
                cfg = ControlFlowGraph.newBuilder(graph).connectBlocks(true).computeLoops(true).computeDominators(true).build();
            }
            return cfg;
        }
    }

    /**
     * The second kill set of a call whose receiver no other thread can reference yet, or null if the
     * regular kill set applies. A constructor is always called on a new object, because the verifier
     * allows no other use of an uninitialized object. Any other call must be on an object allocated
     * in this graph, and {@link #reasonReceiverMayBeVisible} must find no reason against it.
     */
    private LocationIdentity[] unpublishedKills(Invoke invoke, MethodCallTargetNode target, ControlFlow controlFlow, DebugContext debug) {
        if (target.targetMethod().isConstructor()) {
            LocationIdentity[] kills = killSets.unpublishedKillsOf(target);
            if (kills != null) {
                UNPUBLISHED_CONSTRUCTOR_CALLS.increment(debug);
            }
            return kills;
        }
        if (!target.invokeKind().hasReceiver() || target.arguments().isEmpty()) {
            return null;
        }
        ValueNode receiver = GraphUtil.unproxify(target.arguments().get(0));
        FixedNode allocation;
        ResolvedJavaType type;
        if (receiver instanceof NewInstanceNode allocated) {
            allocation = allocated;
            type = allocated.instanceClass();
        } else if (receiver instanceof AllocatedObjectNode allocated && allocated.getVirtualObject() instanceof VirtualInstanceNode virtual && notStoredInOtherObject(virtual, allocated)) {
            allocation = allocated.getCommit();
            type = virtual.type();
        } else {
            return null;
        }
        if (!killSets.keepsReceiverUnpublished(target)) {
            return null;
        }
        String reason = reasonReceiverMayBeVisible(receiver, allocation, type, invoke, controlFlow.get());
        if (reason != null) {
            VISIBLE_NEW_RECEIVER_CALLS.increment(debug);
            debug.log(DebugContext.DETAILED_LEVEL, "%s: the receiver may be visible to other code: %s", invoke, reason);
            return null;
        }
        LocationIdentity[] kills = killSets.unpublishedKillsOf(target);
        if (kills != null) {
            UNPUBLISHED_RECEIVER_CALLS.increment(debug);
        }
        return kills;
    }

    /**
     * Whether an object that partial escape analysis allocates in a commit is not referenced from
     * another object: no commit stores it into a field of another object, and it has no usages other
     * than its own allocation, commits, and states (frame states and the virtual object states that
     * escape analysis adds). Otherwise another object could make it visible without a use of the
     * object itself.
     */
    private static boolean notStoredInOtherObject(VirtualInstanceNode virtual, AllocatedObjectNode allocated) {
        for (Node use : virtual.usages()) {
            if (use == allocated || use instanceof VirtualState) {
                continue;
            }
            if (!(use instanceof CommitAllocationNode commit)) {
                return false;
            }
            int position = 0;
            for (VirtualObjectNode object : commit.getVirtualObjects()) {
                int entries = object.entryCount();
                if (object != virtual) {
                    for (int i = position; i < position + entries; i++) {
                        if (commit.getValues().get(i) == virtual) {
                            return false;
                        }
                    }
                }
                position += entries;
            }
        }
        return true;
    }

    /**
     * Why other code may reference {@code object} when {@code invoke} executes, or null if it cannot.
     * It cannot if all of the following hold:
     * <ul>
     * <li>the allocation (the node itself, or its commit) comes before the call on every path;</li>
     * <li>every loop that contains the call also contains the allocation, so that each execution of
     * the call has a new object;</li>
     * <li>every use through which the object may become visible to other code ({@link ObjectUses})
     * comes after the call. An earlier call on the object is no such use if all its targets keep
     * their receiver unpublished.</li>
     * </ul>
     * A phi takes the object at the end of a predecessor of its merge. If each such end comes after
     * the call, so does every use of the phi on a path where the phi is the object.
     */
    private String reasonReceiverMayBeVisible(ValueNode object, FixedNode allocation, ResolvedJavaType type, Invoke invoke, ControlFlowGraph cfg) {
        FixedNode call = invoke.asFixedNode();
        HIRBlock callBlock = cfg.blockFor(call);
        HIRBlock allocationBlock = cfg.blockFor(allocation);
        if (callBlock == null || allocationBlock == null || !before(allocation, allocationBlock, call, callBlock)) {
            return "allocated after the call on some path";
        }
        CFGLoop<HIRBlock> innermost = callBlock.getLoop();
        if (innermost != null) {
            boolean inside = false;
            for (CFGLoop<HIRBlock> loop = allocationBlock.getLoop(); loop != null && !inside; loop = loop.getParent()) {
                inside = loop == innermost;
            }
            if (!inside) {
                return "allocated outside a loop that contains the call";
            }
        }
        String[] reason = {null};
        ObjectUses.walk(object, resultType -> resultType == null || resultType.isAssignableFrom(type), new ObjectUses.Visitor() {
            @Override
            public boolean callOn(MethodCallTargetNode other) {
                return other.invoke() == invoke || killSets.keepsReceiverUnpublished(other);
            }

            @Override
            public void escape(Node use, ValueNode alias) {
                if (use instanceof ValuePhiNode phi) {
                    for (int i = 0; i < phi.valueCount(); i++) {
                        FixedNode end = phi.valueAt(i) == alias ? phi.merge().phiPredecessorAt(i) : null;
                        HIRBlock endBlock = end == null ? null : cfg.blockFor(end);
                        if (end != null && reason[0] == null && (endBlock == null || !before(call, callBlock, end, endBlock))) {
                            reason[0] = "merged into a phi on a path without the call";
                        }
                    }
                    return;
                }
                FixedNode at = use instanceof CallTargetNode other && other.invoke() != null ? other.invoke().asFixedNode() : use instanceof FixedNode fixed ? fixed : null;
                HIRBlock atBlock = at == null ? null : cfg.blockFor(at);
                if (reason[0] == null && (at == null || at == call || atBlock == null || !before(call, callBlock, at, atBlock))) {
                    reason[0] = (at == null ? "used by a floating node " : "used before the call by ") + use;
                }
            }
        });
        return reason[0];
    }

    /** Whether fixed node {@code x} (in block {@code xBlock}) comes before {@code y} (in {@code yBlock}) on every path to {@code y}. */
    private static boolean before(FixedNode x, HIRBlock xBlock, FixedNode y, HIRBlock yBlock) {
        if (xBlock != yBlock) {
            return xBlock.dominates(yBlock);
        }
        for (FixedNode node : xBlock.getNodes()) {
            if (node == x) {
                return true;
            }
            if (node == y) {
                return false;
            }
        }
        return false;
    }

    /** Restricts a call, and the entry of its exception handler, to what its callees may write plus the VM state. */
    private void narrow(Invoke invoke, LocationIdentity[] locations) {
        List<LocationIdentity> killed = new ArrayList<>(List.of(locations));
        killed.addAll(killSets.killedByEveryCall());
        invoke.setKilledLocationIdentities(killed.toArray(new LocationIdentity[0]));
        if (invoke instanceof InvokeWithExceptionNode withException && withException.exceptionEdge() instanceof ExceptionObjectNode handler) {
            // The handler runs after the callee threw, and before throwing the callee may have written anything it writes normally.
            handler.setKilledLocationIdentities(killed.toArray(new LocationIdentity[0]));
        }
    }
}
