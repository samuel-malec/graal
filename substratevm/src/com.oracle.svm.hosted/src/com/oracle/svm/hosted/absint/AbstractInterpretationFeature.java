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
package com.oracle.svm.hosted.absint;

import java.io.PrintStream;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.concurrent.atomic.LongAdder;

import com.oracle.graal.pointsto.absint.AnalysisLimits;
import com.oracle.graal.pointsto.absint.MethodAnalysis;
import com.oracle.graal.pointsto.absint.MethodEnvironment;
import com.oracle.graal.pointsto.absint.MethodResult;
import com.oracle.graal.pointsto.absint.StampSemantics;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.svm.core.feature.InternalFeature;
import com.oracle.svm.hosted.FeatureImpl;
import com.oracle.svm.hosted.analysis.Inflation;
import com.oracle.svm.shared.feature.AutomaticallyRegisteredFeature;
import com.oracle.svm.shared.option.HostedOptionKey;

import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.debug.DebugContext;
import jdk.graal.compiler.nodes.BinaryOpLogicNode;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.LogicConstantNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.NodeView;
import jdk.graal.compiler.nodes.ReturnNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.UnaryOpLogicNode;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.graal.compiler.options.Option;
import jdk.graal.compiler.options.OptionStability;
import jdk.graal.compiler.printer.GraalDebugHandlersFactory;
import jdk.vm.ci.meta.TriState;

/**
 * Runs {@link MethodAnalysis} with {@link StampSemantics} on the graph of every method the static
 * analysis kept, just before compilation, and prints what it finds. It changes nothing: this is
 * how the analysis is tried on real graphs (does it fail, give up, take long, find anything) before
 * its results are used.
 * <p>
 * The counts compare with what the graph already knows: an {@code if} counts as decided beyond the
 * stamps only if its condition is not already decided by its inputs' own stamps.
 */
@AutomaticallyRegisteredFeature
public final class AbstractInterpretationFeature implements InternalFeature {

    public static final class Options {
        @Option(help = "Run the abstract interpretation of each method before compilation and print what it finds. It changes nothing yet.", //
                stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> AbstractInterpretation = new HostedOptionKey<>(false);
    }

    @Override
    public boolean isInConfiguration(IsInConfigurationAccess access) {
        return Options.AbstractInterpretation.getValue();
    }

    @Override
    public void beforeCompilation(BeforeCompilationAccess a) {
        FeatureImpl.BeforeCompilationAccessImpl access = (FeatureImpl.BeforeCompilationAccessImpl) a;
        Inflation bb = access.getUniverse().getBigBang();
        List<AnalysisMethod> methods = bb.getUniverse().getMethods().stream().filter(m -> m.getAnalyzedGraph() != null).toList();
        Counts counts = new Counts();
        long start = System.nanoTime();
        methods.parallelStream().forEach(method -> analyze(bb, method, counts));
        counts.print(System.out, methods.size(), System.nanoTime() - start);
    }

    @SuppressWarnings("try")
    private static void analyze(Inflation bb, AnalysisMethod method, Counts counts) {

        try (DebugContext debug = new DebugContext.Builder(bb.getOptions(), new GraalDebugHandlersFactory(bb.getSnippetReflectionProvider())).build()) {
            StructuredGraph graph = method.decodeAnalyzedGraph(debug, null);
            long start = System.nanoTime();
            MethodResult<Stamp> result;
            try {
                result = new MethodAnalysis<>(graph, StampSemantics.INSTANCE, MethodEnvironment.unknown(), AnalysisLimits.DEFAULT).run();
            } catch (Throwable t) {
                counts.failed(method, t);
                return;
            }
            counts.record(method, graph, result, System.nanoTime() - start);
        }
    }

    /**
     * Whether the stamps of the condition's inputs alone decide it.
     */
    private static TriState decidedByStamps(LogicNode condition) {
        if (condition instanceof LogicConstantNode constant) {
            return TriState.get(constant.getValue());
        } else if (condition instanceof BinaryOpLogicNode binary) {
            return binary.tryFold(binary.getX().stamp(NodeView.DEFAULT), binary.getY().stamp(NodeView.DEFAULT));
        } else if (condition instanceof UnaryOpLogicNode unary) {
            return unary.tryFold(unary.getValue().stamp(NodeView.DEFAULT));
        }
        return TriState.UNKNOWN;
    }

    private static final class Counts {
        private final LongAdder complete = new LongAdder();
        private final LongAdder incomplete = new LongAdder();
        private final LongAdder failed = new LongAdder();
        private final LongAdder blocks = new LongAdder();
        private final LongAdder unreachableBlocks = new LongAdder();
        private final LongAdder methodsWithUnreachableBlocks = new LongAdder();
        private final LongAdder ifs = new LongAdder();
        private final LongAdder ifsDecided = new LongAdder();
        private final LongAdder ifsDecidedBeyondStamps = new LongAdder();
        private final LongAdder narrowerReturns = new LongAdder();
        private final LongAdder constantReturns = new LongAdder();
        private final LongAdder blockVisits = new LongAdder();
        private final LongAdder nanos = new LongAdder();
        private final List<String> incompleteReasons = Collections.synchronizedList(new ArrayList<>());
        private final List<String> failures = Collections.synchronizedList(new ArrayList<>());
        private final List<Timed> times = Collections.synchronizedList(new ArrayList<>());
        private final List<String> examples = Collections.synchronizedList(new ArrayList<>());

        private record Timed(String method, long nanos, int blocks, int visits) {
        }

        void failed(AnalysisMethod method, Throwable t) {
            failed.increment();
            if (failures.size() < 5) {
                StringWriter trace = new StringWriter();
                t.printStackTrace(new PrintWriter(trace));
                failures.add(method.format("%H.%n(%p)") + ": " + trace);
            }
        }

        void record(AnalysisMethod method, StructuredGraph graph, MethodResult<Stamp> result, long time) {
            nanos.add(time);
            blockVisits.add(result.blockVisits());
            int blockCount = result.cfg().getBlocks().length;
            blocks.add(blockCount);
            times.add(new Timed(method.format("%H.%n(%p)"), time, blockCount, result.blockVisits()));
            if (!result.isComplete()) {
                incomplete.increment();
                if (incompleteReasons.size() < 10) {
                    incompleteReasons.add(method.format("%H.%n(%p)") + ": " + result.incompleteReason());
                }
                return;
            }
            complete.increment();
            int unreachable = 0;
            for (HIRBlock block : result.cfg().getBlocks()) {
                if (!result.isReachable(block)) {
                    unreachable++;
                }
            }
            unreachableBlocks.add(unreachable);
            if (unreachable > 0) {
                methodsWithUnreachableBlocks.increment();
            }
            for (IfNode ifNode : graph.getNodes(IfNode.TYPE)) {
                if (!result.isReachable(ifNode)) {
                    continue;
                }
                ifs.increment();
                TriState outcome = result.outcome(ifNode);
                if (outcome.isKnown()) {
                    ifsDecided.increment();
                    if (decidedByStamps(ifNode.condition()).isUnknown()) {
                        ifsDecidedBeyondStamps.increment();
                        if (examples.size() < 10) {
                            examples.add(method.format("%H.%n(%p)") + ": " + ifNode + " " + ifNode.condition() + " is always " + outcome);
                        }
                    }
                }
            }
            Stamp returned = result.returnValue();
            if (returned != null && !returned.isEmpty()) {
                Stamp declared = null;
                for (ReturnNode returnNode : graph.getNodes(ReturnNode.TYPE)) {
                    if (returnNode.result() != null) {
                        Stamp stamp = returnNode.result().stamp(NodeView.DEFAULT);
                        declared = declared == null ? stamp : declared.meet(stamp);
                    }
                }
                if (declared != null && !declared.equals(returned) && declared.meet(returned).equals(declared)) {
                    narrowerReturns.increment();
                    if (returned.asConstant() != null && declared.asConstant() == null) {
                        constantReturns.increment();
                    }
                }
            }
        }

        void print(PrintStream out, int methods, long wallNanos) {
            out.printf("Abstract interpretation (within methods, stamps): %,d methods in %.1fs (%.1fs CPU)%n", methods, wallNanos / 1e9, nanos.sum() / 1e9);
            out.printf("  complete %,d, gave up %,d, failed %,d; %,d blocks, %,d block visits%n", complete.sum(), incomplete.sum(), failed.sum(), blocks.sum(), blockVisits.sum());
            out.printf("  unreachable blocks the graphs still have: %,d in %,d methods%n", unreachableBlocks.sum(), methodsWithUnreachableBlocks.sum());
            out.printf("  reachable ifs %,d: always the same way %,d, of which %,d not decided by the graph's own stamps%n", ifs.sum(), ifsDecided.sum(), ifsDecidedBeyondStamps.sum());
            out.printf("  methods returning less than their graph's stamps say: %,d, of which %,d return a constant%n", narrowerReturns.sum(), constantReturns.sum());
            for (String example : examples) {
                out.println("  decided: " + example);
            }
            for (String reason : incompleteReasons) {
                out.println("  gave up: " + reason);
            }
            for (String failure : failures) {
                out.println("  failed: " + failure);
            }
            List<Timed> slowest = new ArrayList<>(times);
            slowest.sort(Comparator.comparingLong(Timed::nanos).reversed());
            for (Timed timed : slowest.subList(0, Math.min(5, slowest.size()))) {
                out.printf("  slowest: %s %.1fms, %,d blocks, %,d visits%n", timed.method(), timed.nanos() / 1e6, timed.blocks(), timed.visits());
            }
        }
    }
}
