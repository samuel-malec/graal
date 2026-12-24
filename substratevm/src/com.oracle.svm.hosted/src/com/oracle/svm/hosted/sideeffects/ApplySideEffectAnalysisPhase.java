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
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicLong;
import java.util.stream.Collectors;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.export.ObjectUses;

import jdk.graal.compiler.core.common.cfg.CFGLoop;
import jdk.graal.compiler.debug.DebugContext;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.CallTargetNode;
import jdk.graal.compiler.nodes.FixedNode;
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
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.ResolvedJavaType;

/**
 * Runs right after Native Image's inliners on each of the program's methods. Narrows each call (and
 * the entry of its exception handler) to what its possible callees may write. Inlined code is included: a call's kill set depends on its targets,
 * not on where the call is.
 * <p>
 * With the exception model, a call whose receiver no other thread can see yet uses its targets'
 * second kill sets ({@link KillSets#unpublishedKillsOf}): a call to a constructor, and a call on an
 * object allocated in this graph if {@link #notFresh} finds no reason against it. Native Image's inlining has run a
 * partial escape analysis already, so such an object is a {@link NewInstanceNode}, or an
 * {@link AllocatedObjectNode} of a {@link CommitAllocationNode}.
 */
final class ApplySideEffectAnalysisPhase extends TimedPhase {
    private final KillSets killSets;
    private final String program;
    private final List<String> only;
    private final List<String> skip;
    private final CompiledCodeCounts counts;
    private final AnyCalls anyCalls;
    /** Exception model: the calls given second kill sets; null when the model is off. */
    private final UnpublishedCalls unpublished;

    /** Exception model: how many calls got second kill sets, for timings.txt. */
    static final class UnpublishedCalls {
        final AtomicLong constructors = new AtomicLong();
        final AtomicLong fresh = new AtomicLong();
        final AtomicLong notFresh = new AtomicLong();
        /** Why calls on a new object failed the test, by reason. */
        final Map<String, AtomicLong> whyNotFresh = new ConcurrentHashMap<>();

        String summary() {
            String why = whyNotFresh.entrySet().stream().sorted((a, b) -> Long.compare(b.getValue().get(), a.getValue().get())).map(e -> e.getValue().get() + " " + e.getKey())
                            .collect(Collectors.joining(", "));
            return String.format("exception model: %d calls given second kill sets, %d to constructors and %d on a new object; %d calls on a new object failed the test%s",
                            constructors.get() + fresh.get(), constructors.get(), fresh.get(), notFresh.get(), why.isEmpty() ? "" : " (" + why + ")");
        }
    }

    /**
     * @param only narrow calls only in methods with these name prefixes; all methods if empty
     * @param skip don't narrow calls in methods with these prefixes
     * @param counts where the narrowed calls are listed for counts.txt; null when nothing is counted
     * @param anyCalls where the calls left {@code any} are recorded (measurement only); null when not diagnosed
     * @param unpublished exception model: counts the calls given second kill sets; null when the model is off
     */
    ApplySideEffectAnalysisPhase(StepTimes times, KillSets killSets, String program, List<String> only, List<String> skip, CompiledCodeCounts counts, AnyCalls anyCalls,
                    UnpublishedCalls unpublished) {
        super(times, "apply");
        this.killSets = killSets;
        this.program = program;
        this.only = only;
        this.skip = skip;
        this.counts = counts;
        this.anyCalls = anyCalls;
        this.unpublished = unpublished;
    }

    @Override
    protected void runOn(StructuredGraph graph) {
        if (!Names.inProgram(graph.method(), program)) {
            return;
        }
        List<String> calls = new ArrayList<>();
        boolean narrows = narrowsIn(graph.method());
        Blocks blocks = new Blocks(graph); // made at the first call that needs it (diagnosis, exception model)
        for (Node node : graph.getNodes()) {
            if (narrows && node instanceof Invoke invoke && invoke.callTarget() instanceof MethodCallTargetNode target) {
                LocationIdentity[] locations = unpublished == null ? null : unpublishedKills(invoke, target, blocks);
                if (locations == null) {
                    locations = killSets.killsOf(target);
                }
                if (locations != null) {
                    narrow(invoke, locations);
                    if (counts != null) {
                        calls.add(String.format("%s kills %s", Names.readableName(target.targetMethod()), shown(locations)));
                    }
                    if (anyCalls != null) {
                        anyCalls.narrowed();
                    }
                } else if (anyCalls != null) {
                    anyCalls.record(graph, invoke, target, blocks.get());
                }
            }
        }
        if (counts != null && !calls.isEmpty()) {
            Collections.sort(calls);
            counts.listChanges(graph, calls);
        }
        graph.getDebug().dump(DebugContext.BASIC_LEVEL, graph, "After applying the side-effect analysis");
    }

    /** The graph's blocks with loops and dominators, made on first use. */
    private static final class Blocks {
        private final StructuredGraph graph;
        private ControlFlowGraph cfg;

        Blocks(StructuredGraph graph) {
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
     * Exception model: the second kill set of a call whose receiver no other thread can see yet, or
     * null to use the normal one. A constructor is always called on a new object (the verifier
     * allows no other use of an uninitialized one); any other call needs {@link #notFresh} to find nothing.
     */
    private LocationIdentity[] unpublishedKills(Invoke invoke, MethodCallTargetNode target, Blocks blocks) {
        if (target.targetMethod().isConstructor()) {
            LocationIdentity[] kills = killSets.unpublishedKillsOf(target);
            if (kills != null) {
                unpublished.constructors.incrementAndGet();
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
        } else if (receiver instanceof AllocatedObjectNode allocated && allocated.getVirtualObject() instanceof VirtualInstanceNode virtual && inNoOtherObject(virtual, allocated)) {
            allocation = allocated.getCommit();
            type = virtual.type();
        } else {
            return null;
        }
        if (!killSets.keepsReceiverUnpublished(target)) {
            return null;
        }
        String notFresh = notFresh(receiver, allocation, type, invoke, blocks.get());
        if (notFresh != null) {
            unpublished.notFresh.incrementAndGet();
            unpublished.whyNotFresh.computeIfAbsent(notFresh, k -> new AtomicLong()).incrementAndGet();
            return null;
        }
        LocationIdentity[] kills = killSets.unpublishedKillsOf(target);
        if (kills != null) {
            unpublished.fresh.incrementAndGet();
        }
        return kills;
    }

    /**
     * Exception model: whether an object that partial escape analysis allocates in a commit is held
     * by no other object: no commit stores it into another object's field, and nothing but its own
     * allocation, commits and states (frame states, and what escape analysis adds to them) uses it. Otherwise another object could publish it
     * without a use of the object itself.
     */
    private static boolean inNoOtherObject(VirtualInstanceNode virtual, AllocatedObjectNode allocated) {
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
     * Exception model: why other code may see {@code object} when {@code invoke} runs, or null if
     * it can't. It can't if its allocation (the node itself, or its commit) comes before the call on
     * every path, every loop that contains the call contains the allocation too (so each run of
     * the call has a new object), and every use that may let other code see the object
     * ({@link ObjectUses}) comes after the call. An earlier call on the object is no such use if
     * all its targets keep their receivers unpublished. A phi takes the object at the end of a
     * predecessor; if each such end comes after the call, so does everything done with the phi on a
     * path where it is the object (in a loop, a later run of the call has a new object).
     */
    private String notFresh(ValueNode object, FixedNode allocation, ResolvedJavaType type, Invoke invoke, ControlFlowGraph cfg) {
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
                return "allocated outside a loop the call is in";
            }
        }
        String[] why = {null};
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
                        if (end != null && why[0] == null && (endBlock == null || !before(call, callBlock, end, endBlock))) {
                            why[0] = "merged into a phi on a path without the call";
                        }
                    }
                    return;
                }
                FixedNode at = use instanceof CallTargetNode other && other.invoke() != null ? other.invoke().asFixedNode() : use instanceof FixedNode fixed ? fixed : null;
                HIRBlock atBlock = at == null ? null : cfg.blockFor(at);
                if (why[0] == null && (at == null || at == call || atBlock == null || !before(call, callBlock, at, atBlock))) {
                    // Checkstyle: allow Class.getSimpleName
                    why[0] = (at == null ? "used by a floating " : "used before the call by ") + use.getClass().getSimpleName();
                    // Checkstyle: disallow Class.getSimpleName
                }
            }
        });
        return why[0];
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

    /** Restricts a call, and its exception handler's entry, to what its callees may write plus the VM state. */
    private void narrow(Invoke invoke, LocationIdentity[] locations) {
        List<LocationIdentity> killed = new ArrayList<>(List.of(locations));
        killed.addAll(killSets.killedByEveryCall());
        invoke.setKilledLocationIdentities(killed.toArray(new LocationIdentity[0]));
        if (invoke instanceof InvokeWithExceptionNode withException && withException.exceptionEdge() instanceof ExceptionObjectNode handler) {
            // The handler runs after the callee threw; before throwing, the callee may have written
            // anything it writes normally.
            handler.setKilledLocationIdentities(killed.toArray(new LocationIdentity[0]));
        }
    }

    /** A call's kill set for counts.txt: short location names, without the VM state. */
    private String shown(LocationIdentity[] locations) {
        LocationIdentity[] set = Invoke.killSet(Arrays.stream(locations).filter(l -> !killSets.isVMState(l)).toArray(LocationIdentity[]::new));
        return set.length == 0 ? "nothing" : Arrays.stream(set).map(l -> Names.simpleName(l.toString())).collect(Collectors.joining(" "));
    }

    /** Whether calls in this method are narrowed, given the only/skip options. */
    private boolean narrowsIn(ResolvedJavaMethod method) {
        if (only.isEmpty() && skip.isEmpty()) {
            return true;
        }
        String name = Names.exportName(method);
        return (only.isEmpty() || only.stream().anyMatch(name::startsWith)) && skip.stream().noneMatch(name::startsWith);
    }
}
