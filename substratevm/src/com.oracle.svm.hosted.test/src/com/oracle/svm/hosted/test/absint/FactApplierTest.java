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
package com.oracle.svm.hosted.test.absint;

import java.util.ArrayList;
import java.util.Collection;
import java.util.EnumSet;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;
import java.util.function.Supplier;

import org.junit.Assert;
import org.junit.Test;

import com.oracle.graal.pointsto.absint.AnalysisLimits;
import com.oracle.graal.pointsto.absint.FactApplier;
import com.oracle.graal.pointsto.absint.MethodEnvironment;
import com.oracle.graal.pointsto.absint.MethodResult;
import com.oracle.graal.pointsto.absint.ProgramAnalysis;
import com.oracle.graal.pointsto.absint.StampSemantics;

import jdk.graal.compiler.core.common.CompilationIdentifier;
import jdk.graal.compiler.core.common.type.IntegerStamp;
import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.core.common.type.StampFactory;
import jdk.graal.compiler.core.test.GraalCompilerTest;
import jdk.graal.compiler.nodes.ConstantNode;
import jdk.graal.compiler.nodes.DeoptimizeNode;
import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.ReturnNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.graal.compiler.options.OptionValues;
import jdk.vm.ci.meta.DeoptimizationAction;
import jdk.vm.ci.meta.DeoptimizationReason;
import jdk.vm.ci.meta.ResolvedJavaMethod;

/**
 * Compiles methods with the facts of {@link ProgramAnalysis} applied by {@link FactApplier}, on
 * HotSpot, and checks that they compute what the interpreter computes. Code found never to run
 * becomes a deoptimization with reason {@link DeoptimizationReason#UnreachedCode}, and every run
 * checks that none happened: reaching one would mean a wrong fact.
 */
public class FactApplierTest extends GraalCompilerTest {

    /* Within one method. */

    /** Inside x > 5, x < 3 never holds. */
    public static int pathContradiction(int x) {
        if (x > 5) {
            if (x < 3) {
                return -1;
            }
            return x;
        }
        return 0;
    }

    /** Inside i < 10, i >= 11 never holds. */
    public static int deadInLoop(int n) {
        int sum = 0;
        for (int i = 0; i < 10; i++) {
            if (i >= 11) {
                return -1;
            }
            sum += n;
        }
        return sum;
    }

    /** With x > 10, case 5 never runs. */
    public static int deadCase(int x) {
        if (x > 10) {
            switch (x) {
                case 5:
                    return -1;
                case 20:
                    return 20;
                default:
                    return 1;
            }
        }
        return 0;
    }

    /* Across methods. */

    /** small returns [0, 15], so y > 100 never holds. */
    public static int narrowReturn(int x) {
        int y = small(x);
        if (y > 100) {
            return -1;
        }
        return y;
    }

    @BytecodeParserNeverInline
    static int small(int x) {
        return x & 0xF;
    }

    /** neverReturns never returns, so nothing after its call runs. */
    public static int afterNeverReturns(int x) {
        if (x > 0) {
            int y = neverReturns(x);
            return y + 1;
        }
        return 0;
    }

    @BytecodeParserNeverInline
    static int neverReturns(int x) {
        throw new IllegalArgumentException("x = " + x);
    }

    /** The same with a void call: nothing after it runs either. */
    public static int afterVoidNeverReturns(int x) {
        if (x > 0) {
            voidNeverReturns(x);
            return 1;
        }
        return 0;
    }

    @BytecodeParserNeverInline
    static void voidNeverReturns(int x) {
        throw new IllegalArgumentException("x = " + x);
    }

    /** small's result is in [0, 15]: a value fact for the compiler. */
    public static int scaledSmall(int x) {
        int y = small(x);
        return y * 3 + 1;
    }

    /**
     * nonZero's result is never 0 though its range is all ints: a fact only a check for 0 can
     * test.
     */
    public static int divideByNonZero(int x) {
        return 1000 / nonZero(x);
    }

    @BytecodeParserNeverInline
    static int nonZero(int x) {
        if (x != 0) {
            return x;
        }
        return 1;
    }

    /** Plus one, for a fact the test makes up. */
    public static int plusOne(int x) {
        return x + 1;
    }

    /** What the made-up fact's check returns when it fails. */
    private static final int CAUGHT = -12345;

    private static final int[] INPUTS = {Integer.MIN_VALUE, -100, -1, 0, 1, 2, 3, 5, 6, 10, 11, 15, 16, 20, 100, 1000, Integer.MAX_VALUE};

    /** Whether facts are applied (apply mode) or checked (check mode). */
    private boolean foldIfs = true;
    /** A made-up fact plusOne's parameter gets instead of the analysis' facts, if any. */
    private IntegerStamp madeUp;
    /** How many conditions the made-up fact's check needs. */
    private int madeUpConditions;
    private final Map<String, FactApplier.Applied> applied = new HashMap<>();
    private final Map<String, Integer> values = new HashMap<>();

    @Test
    public void foldedIfsKeepResults() {
        runAll("pathContradiction", "deadInLoop", "narrowReturn");
        Assert.assertEquals(1, applied.get("pathContradiction").foldedIfs());
        Assert.assertEquals(1, applied.get("deadInLoop").foldedIfs());
        Assert.assertEquals(1, applied.get("narrowReturn").foldedIfs());
    }

    @Test
    public void deadCodeIsNeverReached() {
        runAll("deadCase", "afterNeverReturns", "afterVoidNeverReturns");
        Assert.assertEquals("the dead case", 1, applied.get("deadCase").sinks());
        Assert.assertEquals("after the call", 1, applied.get("afterNeverReturns").sinks());
        Assert.assertEquals("after the void call", 1, applied.get("afterVoidNeverReturns").sinks());
    }

    /** Call results given to the compiler as Pi nodes keep the results the same. */
    @Test
    public void valueFactsKeepResults() {
        runAll("scaledSmall", "narrowReturn", "divideByNonZero");
        Assert.assertEquals(1, (int) values.get("scaledSmall"));
        Assert.assertEquals(1, (int) values.get("narrowReturn"));
        Assert.assertEquals(1, (int) values.get("divideByNonZero"));
    }

    /** In check mode, the same facts are checked and hold. */
    @Test
    public void checkedValueFactsHold() {
        foldIfs = false;
        runAll("scaledSmall", "narrowReturn");
        Assert.assertEquals(1, (int) values.get("scaledSmall"));
    }

    /** In check mode, "never 0" with a range that includes 0 gets a check of its own, and holds. */
    @Test
    public void checkedNeverZeroHolds() {
        foldIfs = false;
        runAll("divideByNonZero");
        Assert.assertEquals(1, (int) values.get("divideByNonZero"));
    }

    /** A wrong fact is caught by its check: "x is in [0, 10]", called with 20. */
    @Test
    public void wrongFactIsCaught() {
        assertCaught(IntegerStamp.create(32, 0, 10), 1, 5, 20);
    }

    /**
     * A wrong "never 0" is caught where the range and masks allow 0: in all ints, as after
     * {@code x != 0}, and in [-2, 1] (no bit common to -2 and 1, so the masks don't exclude 0),
     * called with 0.
     */
    @Test
    public void wrongNeverZeroIsCaught() {
        IntegerStamp nonZero = (IntegerStamp) StampFactory.nonZeroInt();
        assertCaught(nonZero, 1, -7, 0);
        assertCaught(IntegerStamp.create(32, -2, 1).join(nonZero), 2, 1, 0);
    }

    /** plusOne with {@code fact} checked: {@code holds} passes the check, {@code wrong} fails it. */
    private void assertCaught(IntegerStamp fact, int conditions, int holds, int wrong) {
        resetCache();
        madeUp = fact;
        madeUpConditions = conditions;
        ResolvedJavaMethod method = getResolvedJavaMethod("plusOne");
        Assert.assertEquals(holds + 1, executeActual(method, null, holds).returnValue);
        Assert.assertEquals(CAUGHT, executeActual(method, null, wrong).returnValue);
    }

    /** In check mode, the dead sides of decided ifs get a sink instead of being folded. */
    @Test
    public void checkedDeadSidesAreNeverReached() {
        foldIfs = false;
        runAll("pathContradiction", "deadInLoop", "narrowReturn");
        for (String name : List.of("pathContradiction", "deadInLoop", "narrowReturn")) {
            Assert.assertEquals(name, 0, applied.get(name).foldedIfs());
            Assert.assertEquals(name, 1, applied.get(name).sinks());
        }
    }

    private void runAll(String... names) {
        /* The compiled code is cached across tests: compile again, with this test's facts. */
        resetCache();
        for (String name : names) {
            ResolvedJavaMethod method = getResolvedJavaMethod(name);
            for (int x : INPUTS) {
                Result expected = executeExpected(method, null, x);
                testAgainstExpected(getInitialOptions(), method, expected, EnumSet.of(DeoptimizationReason.UnreachedCode), null, x);
            }
            Assert.assertNotNull("not compiled: " + name, applied.get(name));
        }
    }

    /**
     * The graph to compile: the method is analyzed with the methods of this class it calls
     * directly, and the facts are applied to the graph its final analysis ran on.
     */
    @Override
    protected StructuredGraph parseForCompile(ResolvedJavaMethod method, CompilationIdentifier compilationId, OptionValues options) {
        StructuredGraph graph = super.parseForCompile(method, compilationId, options);
        if (madeUp != null) {
            FactApplier.ValueFact fact = new FactApplier.ValueFact(graph.getParameter(0), madeUp, graph.start(), "x is in " + madeUp);
            Assert.assertEquals("conditions for " + madeUp, madeUpConditions, FactApplier.checkValues(List.of(fact), FactApplierTest::caught));
            return graph;
        }
        List<ResolvedJavaMethod> methods = new ArrayList<>();
        methods.add(method);
        for (Invoke invoke : graph.getInvokes()) {
            if (invoke.callTarget() instanceof MethodCallTargetNode callTarget && callTarget.invokeKind().isDirect() &&
                            callTarget.targetMethod().getDeclaringClass().equals(method.getDeclaringClass()) && !methods.contains(callTarget.targetMethod())) {
                methods.add(callTarget.targetMethod());
            }
        }
        List<MethodResult<Stamp>> results = new ArrayList<>();
        List<MethodEnvironment<Stamp>> environments = new ArrayList<>();
        ProgramAnalysis.Program program = new ProgramAnalysis.Program() {
            @Override
            public List<ResolvedJavaMethod> methods() {
                return methods;
            }

            @Override
            public String openReason(ResolvedJavaMethod m) {
                return m.equals(method) ? "compiled by the test" : null;
            }

            @Override
            public <T> T withGraph(ResolvedJavaMethod m, Function<StructuredGraph, T> action) {
                /* The analysis only reads graphs, so the method's own graph can be analyzed every time. */
                return action.apply(m.equals(method) ? graph : parseEager(m, StructuredGraph.AllowAssumptions.YES));
            }

            @Override
            public Collection<? extends ResolvedJavaMethod> callees(Invoke invoke) {
                if (invoke.callTarget() instanceof MethodCallTargetNode callTarget && callTarget.invokeKind().isDirect()) {
                    return List.of(callTarget.targetMethod());
                }
                return null;
            }
        };
        ProgramAnalysis.Listener<Stamp> listener = new ProgramAnalysis.Listener<>() {
            @Override
            public void acrossMethods(ResolvedJavaMethod m, StructuredGraph analyzed, MethodResult<Stamp> result, MethodEnvironment<Stamp> environment) {
                if (analyzed == graph) {
                    results.add(result);
                    environments.add(environment);
                }
            }

            @Override
            public void failed(ResolvedJavaMethod m, Throwable failure) {
                throw new AssertionError("analysis of " + m.getName() + " failed", failure);
            }
        };
        new ProgramAnalysis<>(program, StampSemantics.INSTANCE, AnalysisLimits.DEFAULT, ProgramAnalysis.Limits.DEFAULT, listener, false).run();
        Assert.assertEquals("one final analysis of " + method.getName(), 1, results.size());
        Assert.assertTrue("the analysis of " + method.getName() + " gave up", results.get(0).isComplete());
        List<FactApplier.ValueFact> valueFacts = FactApplier.valueFacts(results.get(0), environments.get(0));
        applied.put(method.getName(), FactApplier.apply(results.get(0), foldIfs, FactApplierTest::unreachedCode));
        values.put(method.getName(), foldIfs ? FactApplier.applyValues(valueFacts) : FactApplier.checkValues(valueFacts, FactApplierTest::unreachedCode));
        return graph;
    }

    private static FixedNode caught(StructuredGraph graph, @SuppressWarnings("unused") Supplier<String> claim) {
        return graph.add(new ReturnNode(ConstantNode.forInt(CAUGHT, graph)));
    }

    private static FixedNode unreachedCode(StructuredGraph graph, @SuppressWarnings("unused") Supplier<String> claim) {
        return graph.add(new DeoptimizeNode(DeoptimizationAction.None, DeoptimizationReason.UnreachedCode));
    }
}
