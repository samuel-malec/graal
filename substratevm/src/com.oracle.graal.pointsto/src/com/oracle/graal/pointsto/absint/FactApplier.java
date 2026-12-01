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

import jdk.graal.compiler.debug.GraalError;
import jdk.graal.compiler.nodes.AbstractMergeNode;
import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.FixedWithNextNode;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.LogicConstantNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.StartNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.graal.compiler.nodes.util.GraphUtil;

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
