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
package com.oracle.graal.pointsto.absint;

import java.util.List;
import java.util.Map;

import org.graalvm.collections.EconomicMap;
import org.graalvm.collections.MapCursor;
import org.graalvm.collections.UnmodifiableEconomicMap;

import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.ReturnNode;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.cfg.ControlFlowGraph;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.vm.ci.meta.TriState;

/**
 * What {@link MethodAnalysis} found for one method. Everything here holds whenever the method runs
 * with parameters and call results within what its {@link MethodEnvironment} said.
 * <p>
 * If the analysis gave up ({@link #isComplete()} is false), nothing is known: every query answers
 * {@code null}, {@link TriState#UNKNOWN} or "reachable".
 */
public final class MethodResult<V> {

    private final MethodAnalysis<V> analysis;
    private final ControlFlowGraph cfg;
    private final String incompleteReason;
    private final int blockVisits;

    MethodResult(MethodAnalysis<V> analysis) {
        this.analysis = analysis;
        this.cfg = analysis.cfg();
        this.incompleteReason = null;
        this.blockVisits = analysis.blockVisits();
    }

    private MethodResult(ControlFlowGraph cfg, String incompleteReason, int blockVisits) {
        this.analysis = null;
        this.cfg = cfg;
        this.incompleteReason = incompleteReason;
        this.blockVisits = blockVisits;
    }

    static <V> MethodResult<V> incomplete(ControlFlowGraph cfg, String reason, int blockVisits) {
        return new MethodResult<>(cfg, reason, blockVisits);
    }

    public boolean isComplete() {
        return analysis != null;
    }

    /** Why the analysis gave up, or null if it didn't. */
    public String incompleteReason() {
        return incompleteReason;
    }

    public ControlFlowGraph cfg() {
        return cfg;
    }

    /** False only if the block can never run. */
    public boolean isReachable(HIRBlock block) {
        return analysis == null || analysis.isReachable(block);
    }

    /** False only if {@code node} can never run. */
    public boolean isReachable(FixedNode node) {
        return isReachable(cfg.blockFor(node));
    }

    /**
     * {@link TriState#TRUE} or {@link TriState#FALSE} if {@code ifNode} always goes the same way when
     * it runs, otherwise {@link TriState#UNKNOWN}. An {@code if} that never runs is
     * {@link TriState#UNKNOWN}; ask {@link #isReachable} for that.
     */
    public TriState outcome(IfNode ifNode) {
        if (analysis == null) {
            return TriState.UNKNOWN;
        }
        TriState outcome = analysis.outcomes().get(ifNode);
        return outcome == null ? TriState.UNKNOWN : outcome;
    }

    /**
     * Whether the method can return normally: some return runs. True if the analysis gave up, false
     * for a method that always throws, loops forever or calls something that never returns.
     */
    public boolean returns() {
        if (analysis == null) {
            return true;
        }
        for (ReturnNode returnNode : cfg.graph.getNodes(ReturnNode.TYPE)) {
            HIRBlock block = cfg.blockFor(returnNode);
            if (analysis.isReachable(block) && analysis.stoppedAfter(block) == null) {
                return true;
            }
        }
        return false;
    }

    /**
     * What the method can return: the join over its reachable returns. Bottom if it never returns
     * normally, though for a method without any return there is no node to make bottom from, so
     * that is null like for a method that returns nothing: ask {@link #returns()}. Null too if the
     * analysis gave up.
     */
    public V returnValue() {
        if (analysis == null) {
            return null;
        }
        V result = null;
        MapCursor<ReturnNode, V> cursor = analysis.returns().getEntries();
        while (cursor.advance()) {
            result = result == null ? cursor.getValue() : analysis.lattice().join(result, cursor.getValue());
        }
        if (result == null) {
            /* No return is reachable: bottom, if the method returns a value at all. */
            for (ReturnNode returnNode : cfg.graph.getNodes(ReturnNode.TYPE)) {
                if (returnNode.result() != null) {
                    return analysis.semantics().bottom(returnNode.result());
                }
            }
        }
        return result;
    }

    /**
     * The node after which nothing in {@code block} runs, though the block itself does: a call that
     * never returns, a guard that always fails, a node whose value can't exist, or the node before an
     * {@code if} neither side of which can be taken. Null if the block's end runs, if the block never
     * runs, or if the analysis gave up.
     */
    public FixedNode stopsAfter(HIRBlock block) {
        return analysis == null || !analysis.isReachable(block) ? null : analysis.stoppedAfter(block);
    }

    /** The values of {@code invoke}'s arguments when it runs, or null if unknown or never run. */
    public List<V> arguments(Invoke invoke) {
        return analysis == null ? null : analysis.arguments().get(invoke.asNode());
    }

    /**
     * The facts {@code invoke} passes on its arguments' fields when it runs, keyed by the callee's
     * parameters ({@link FieldFacts}). Empty if none, if unknown, or if the call never runs.
     */
    public Map<FieldFacts.Key, FieldFacts.Fact<V>> argumentFields(Invoke invoke) {
        if (analysis == null) {
            return Map.of();
        }
        Map<FieldFacts.Key, FieldFacts.Fact<V>> passed = analysis.argumentFields().get(invoke.asNode());
        return passed == null ? Map.of() : passed;
    }

    /** The loads a field fact narrowed, with the fact; empty if the analysis gave up. */
    public UnmodifiableEconomicMap<ValueNode, FieldFacts.Fact<V>> fieldLoads() {
        return analysis == null ? EconomicMap.emptyMap() : analysis.loadFacts();
    }

    /**
     * The value of {@code node} at the start of {@code block}, where it must be available. Null if
     * the analysis gave up or the block never runs.
     */
    public V valueAtEntry(ValueNode node, HIRBlock block) {
        return analysis == null ? null : analysis.valueAtEntry(node, block);
    }

    /** How many times blocks were analyzed: a measure of the analysis' cost. */
    public int blockVisits() {
        return blockVisits;
    }

    /** The most rounds any loop needed to stabilise, before narrowing. */
    public int maxLoopRounds() {
        return analysis == null ? 0 : analysis.maxLoopRounds();
    }

    @Override
    public String toString() {
        if (analysis == null) {
            return "MethodResult[incomplete: " + incompleteReason + "]";
        }
        int unreachable = 0;
        for (HIRBlock block : cfg.getBlocks()) {
            if (!analysis.isReachable(block)) {
                unreachable++;
            }
        }
        return "MethodResult[blocks=" + cfg.getBlocks().length + ", unreachable=" + unreachable + ", return=" + returnValue() + ", visits=" + blockVisits + "]";
    }
}
