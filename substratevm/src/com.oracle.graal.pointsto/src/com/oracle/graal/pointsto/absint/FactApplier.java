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

import java.util.ArrayList;
import java.util.List;
import java.util.function.Supplier;

import jdk.graal.compiler.core.common.type.IntegerStamp;
import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.debug.GraalError;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.AbstractMergeNode;
import jdk.graal.compiler.nodes.BeginNode;
import jdk.graal.compiler.nodes.ConstantNode;
import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.FixedWithNextNode;
import jdk.graal.compiler.nodes.FrameState;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.InvokeWithExceptionNode;
import jdk.graal.compiler.nodes.LogicConstantNode;
import jdk.graal.compiler.nodes.LogicNegationNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.NodeView;
import jdk.graal.compiler.nodes.ParameterNode;
import jdk.graal.compiler.nodes.PiNode;
import jdk.graal.compiler.nodes.StartNode;
import jdk.graal.compiler.nodes.StateSplit;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.calc.AndNode;
import jdk.graal.compiler.nodes.calc.IntegerBelowNode;
import jdk.graal.compiler.nodes.calc.IntegerEqualsNode;
import jdk.graal.compiler.nodes.calc.SubNode;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.graal.compiler.nodes.extended.BranchProbabilityNode;
import jdk.graal.compiler.nodes.extended.ValueAnchorNode;
import jdk.graal.compiler.nodes.util.GraphUtil;
import jdk.vm.ci.code.CodeUtil;

/**
 * Changes a method's graph to use what {@link MethodAnalysis} proved about it: code proven never to
 * run is replaced by what a {@link Sink} makes, and, if asked, an {@code if} proven to always go
 * the same way gets a constant condition, which the canonicalizer then folds.
 * <p>
 * Code stops running at the edges from code that runs into code that doesn't, so that is where
 * the changes go, and everything past them goes with them: the dead side of a decided {@code if},
 * a dead successor of a switch or of a call's normal edge, and the rest of a block after a call
 * that never returns, a guard that always fails or a value that can't exist
 * ({@link MethodResult#stopsAfter}).
 * <p>
 * A sink that fails with a message makes a checked mode: if a fact is wrong, the program says so
 * instead of misbehaving. A sink that is a dead end makes the fact an optimization.
 * <p>
 * Values are facts too ({@link #valueFacts}): a parameter or call result whose range is narrower
 * than its stamp. {@link #applyValues} gives the compiler the range as a Pi node, as strengthening
 * does with what points-to found; {@link #checkValues} puts a check there instead. Only integers:
 * what the analysis knows about objects (types, null) mostly repeats points-to's facts, which are
 * in the graphs already.
 */
public final class FactApplier {

    /** Makes what replaces code that never runs. */
    public interface Sink {
        /**
         * A new chain of fixed nodes in {@code graph} that ends in a control sink, to put where code
         * never runs. {@code claim} says what the analysis proved there, for a message.
         */
        FixedNode create(StructuredGraph graph, Supplier<String> claim);
    }

    /** What {@link #apply} changed: ifs given a constant condition, places that got a sink. */
    public record Applied(int foldedIfs, int sinks) {
        public boolean changed() {
            return foldedIfs > 0 || sinks > 0;
        }
    }

    private FactApplier() {
    }

    /**
     * Changes the graph {@code result} was computed on. With {@code foldIfs}, decided ifs get a
     * constant condition; without, their dead side gets a sink like every other place that never
     * runs. The result describes the graph as it was, so it must not be used afterwards.
     */
    public static Applied apply(MethodResult<?> result, boolean foldIfs, Sink sink) {
        GraalError.guarantee(result.isComplete(), "an incomplete result proves nothing");
        StructuredGraph graph = result.cfg().graph;
        List<IfNode> folded = new ArrayList<>();
        List<FixedWithNextNode> ends = new ArrayList<>();
        List<Supplier<String>> claims = new ArrayList<>();
        /* First find every place, then change the graph, which makes the blocks stale. */
        for (HIRBlock block : result.cfg().getBlocks()) {
            if (!result.isReachable(block)) {
                continue;
            }
            FixedNode stop = result.stopsAfter(block);
            if (stop != null) {
                if (stop instanceof FixedWithNextNode node) {
                    ends.add(node);
                    claims.add(() -> "nothing after " + node + " runs");
                }
                continue;
            }
            if (block.getEndNode() instanceof IfNode ifNode && result.outcome(ifNode).isKnown()) {
                boolean outcome = result.outcome(ifNode).toBoolean();
                if (foldIfs) {
                    folded.add(ifNode);
                } else {
                    ends.add(ifNode.getSuccessor(!outcome));
                    claims.add(() -> ifNode + " " + ifNode.condition() + " is always " + outcome);
                }
                continue;
            }
            for (int i = 0; i < block.getSuccessorCount(); i++) {
                HIRBlock successor = block.getSuccessorAt(i);
                if (!result.isReachable(successor) && !(successor.getBeginNode() instanceof AbstractMergeNode)) {
                    /* A merge never runs only if its predecessors' ends don't: they come first. */
                    FixedWithNextNode begin = successor.getBeginNode();
                    ends.add(begin);
                    claims.add(() -> begin + " after " + block.getEndNode() + " never runs");
                }
            }
        }
        int foldedIfs = 0;
        for (IfNode ifNode : folded) {
            if (ifNode.isAlive()) {
                LogicNode condition = ifNode.condition();
                ifNode.setCondition(LogicConstantNode.forBoolean(result.outcome(ifNode).toBoolean(), graph));
                GraphUtil.tryKillUnused(condition);
                foldedIfs++;
            }
        }
        int sinks = 0;
        for (int i = 0; i < ends.size(); i++) {
            FixedWithNextNode node = ends.get(i);
            if (node.isAlive() && node.next() != null) {
                endAfter(node, sink.create(graph, claims.get(i)));
                sinks++;
            }
        }
        return new Applied(foldedIfs, sinks);
    }

    /**
     * A value the analysis knows better than the graph: a parameter or a call result, the stamp it
     * always has, and the node after which that holds (the start, or the call).
     */
    public record ValueFact(ValueNode node, IntegerStamp stamp, FixedWithNextNode after, String claim) {
    }

    /**
     * The parameters and call results whose ranges the final analysis knows better than their
     * stamps, found before the graph changes.
     */
    public static List<ValueFact> valueFacts(MethodResult<Stamp> result, MethodEnvironment<Stamp> environment) {
        List<ValueFact> facts = new ArrayList<>();
        if (!result.isComplete()) {
            return facts;
        }
        StructuredGraph graph = result.cfg().graph;
        for (ParameterNode parameter : graph.getNodes(ParameterNode.TYPE)) {
            IntegerStamp fact = narrower(parameter, environment.parameter(parameter));
            if (fact != null) {
                facts.add(new ValueFact(parameter, fact, graph.start(), "parameter " + parameter.index() + " is in " + fact));
            }
        }
        for (Node node : graph.getNodes()) {
            if (node instanceof Invoke invoke && node instanceof ValueNode value && result.arguments(invoke) != null) {
                IntegerStamp fact = narrower(value, environment.invokeResult(invoke));
                if (fact != null) {
                    FixedWithNextNode after = invoke instanceof InvokeWithExceptionNode withException ? (FixedWithNextNode) withException.next() : (FixedWithNextNode) node;
                    facts.add(new ValueFact(value, fact, after, node + " returned something in " + fact));
                }
            }
        }
        return facts;
    }

    /** {@code given} met with the node's own stamp, if that is a narrower integer stamp and the value is used. */
    private static IntegerStamp narrower(ValueNode node, Stamp given) {
        if (given == null || !hasValueUsages(node)) {
            return null;
        }
        Stamp own = node.stamp(NodeView.DEFAULT);
        Stamp fact = StampSemantics.INSTANCE.lattice().meet(own, given);
        if (!(own instanceof IntegerStamp) || !(fact instanceof IntegerStamp integer) || fact.isEmpty() || fact.equals(own)) {
            return null;
        }
        return integer;
    }

    private static boolean hasValueUsages(ValueNode node) {
        for (Node usage : node.usages()) {
            if (!(usage instanceof FrameState)) {
                return true;
            }
        }
        return false;
    }

    /**
     * Gives each fact to the compiler: a Pi node anchored where the fact starts to hold, or the
     * constant if the value is one. Returns how many were given.
     */
    public static int applyValues(List<ValueFact> facts) {
        int applied = 0;
        for (ValueFact fact : facts) {
            ValueNode node = fact.node();
            if (!node.isAlive() || !fact.after().isAlive()) {
                continue;
            }
            StructuredGraph graph = node.graph();
            ValueNode replacement;
            if (fact.stamp().asConstant() != null) {
                replacement = ConstantNode.forIntegerBits(fact.stamp().getBits(), fact.stamp().lowerBound(), graph);
            } else {
                ValueAnchorNode anchor = graph.add(new ValueAnchorNode());
                graph.addAfterFixed(fact.after(), anchor);
                replacement = graph.unique(new PiNode(node, fact.stamp(), anchor));
            }
            /* As strengthening does: the anchor's own state keeps the value as it was. */
            FrameState anchorState = node instanceof StateSplit split ? split.stateAfter() : graph.start().stateAfter();
            node.replaceAtUsages(replacement, usage -> usage != replacement && usage != anchorState);
            applied++;
        }
        return applied;
    }

    /**
     * Checks each fact where it starts to hold: a value outside the fact's range, with bits its
     * masks exclude, or 0 where the fact excludes it, goes to what {@code sink} makes. Every fact
     * gets at least one check, so that apply mode never uses a fact check mode didn't test. Returns
     * how many checks were put in.
     */
    public static int checkValues(List<ValueFact> facts, Sink sink) {
        int checks = 0;
        for (ValueFact fact : facts) {
            ValueNode node = fact.node();
            if (!node.isAlive() || !fact.after().isAlive()) {
                continue;
            }
            List<LogicNode> conditions = conditions(node, fact.stamp());
            GraalError.guarantee(!conditions.isEmpty(), "no condition tests the fact %s", fact.claim());
            for (LogicNode holds : conditions) {
                insertCheck(fact.after(), holds, sink, fact::claim);
                checks++;
            }
        }
        return checks;
    }

    /** Conditions that hold exactly when {@code value} is within {@code fact}, as far as it is narrower than the value's stamp. */
    private static List<LogicNode> conditions(ValueNode value, IntegerStamp fact) {
        StructuredGraph graph = value.graph();
        IntegerStamp own = (IntegerStamp) value.stamp(NodeView.DEFAULT);
        int bits = fact.getBits();
        List<LogicNode> conditions = new ArrayList<>();
        if (fact.lowerBound() != own.lowerBound() || fact.upperBound() != own.upperBound()) {
            /* lower <= value <= upper as one unsigned comparison: value - lower |<| upper - lower + 1. */
            ValueNode offset = SubNode.create(value, ConstantNode.forIntegerBits(bits, fact.lowerBound()), NodeView.DEFAULT);
            ValueNode width = ConstantNode.forIntegerBits(bits, fact.upperBound() - fact.lowerBound() + 1);
            conditions.add(graph.addOrUniqueWithInputs(IntegerBelowNode.create(offset, width, NodeView.DEFAULT)));
        }
        IntegerStamp ranged = IntegerStamp.create(bits, fact.lowerBound(), fact.upperBound());
        long mask = CodeUtil.mask(bits);
        if ((fact.mayBeSet() & ~ranged.mayBeSet()) != 0 || (ranged.mayBeSet() & ~fact.mayBeSet()) != 0) {
            /* Bits that may not be set are clear. */
            ValueNode excluded = AndNode.create(value, ConstantNode.forIntegerBits(bits, ~fact.mayBeSet() & mask), NodeView.DEFAULT);
            conditions.add(graph.addOrUniqueWithInputs(IntegerEqualsNode.create(excluded, ConstantNode.forIntegerBits(bits, 0), NodeView.DEFAULT)));
        }
        if (fact.mustBeSet() != ranged.mustBeSet()) {
            /* Bits that must be set are set. */
            ValueNode required = AndNode.create(value, ConstantNode.forIntegerBits(bits, fact.mustBeSet()), NodeView.DEFAULT);
            conditions.add(graph.addOrUniqueWithInputs(IntegerEqualsNode.create(required, ConstantNode.forIntegerBits(bits, fact.mustBeSet()), NodeView.DEFAULT)));
        }
        if (!fact.contains(0) && fact.lowerBound() <= 0 && 0 <= fact.upperBound() && fact.mustBeSet() == 0 && own.contains(0)) {
            /* Not 0, which the range and masks allow: what x != 0 tells (the stamp's "{!=0}"). */
            LogicNode isZero = IntegerEqualsNode.create(value, ConstantNode.forIntegerBits(bits, 0), NodeView.DEFAULT);
            conditions.add(graph.addOrUniqueWithInputs(LogicNegationNode.create(isZero)));
        }
        return conditions;
    }

    /** After {@code after}: if {@code holds}, go on; else go to the sink. */
    private static void insertCheck(FixedWithNextNode after, LogicNode holds, Sink sink, Supplier<String> claim) {
        StructuredGraph graph = after.graph();
        FixedNode next = after.next();
        after.setNext(null);
        BeginNode pass = graph.add(new BeginNode());
        pass.setNext(next);
        BeginNode fail = graph.add(new BeginNode());
        fail.setNext(sink.create(graph, claim));
        after.setNext(graph.add(new IfNode(holds, pass, fail, BranchProbabilityNode.EXTREMELY_FAST_PATH_PROFILE)));
    }

    /** Replaces the body of a method that is never called. */
    public static void neverCalled(StructuredGraph graph, Sink sink) {
        StartNode start = graph.start();
        endAfter(start, sink.create(graph, () -> "the method is never called"));
    }

    private static void endAfter(FixedWithNextNode node, FixedNode replacement) {
        FixedNode next = node.next();
        node.setNext(replacement);
        if (next != null) {
            GraphUtil.killCFG(next);
        }
    }
}
