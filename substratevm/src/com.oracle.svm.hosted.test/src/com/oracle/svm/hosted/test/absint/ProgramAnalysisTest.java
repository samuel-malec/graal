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

import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.function.Function;

import org.junit.Assert;
import org.junit.Test;

import com.oracle.graal.pointsto.absint.AnalysisLimits;
import com.oracle.graal.pointsto.absint.FactApplier;
import com.oracle.graal.pointsto.absint.Lattice;
import com.oracle.graal.pointsto.absint.MethodEnvironment;
import com.oracle.graal.pointsto.absint.MethodResult;
import com.oracle.graal.pointsto.absint.ProgramAnalysis;
import com.oracle.graal.pointsto.absint.StampSemantics;

import jdk.graal.compiler.core.common.type.AbstractObjectStamp;
import jdk.graal.compiler.core.common.type.IntegerStamp;
import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.core.common.type.StampFactory;
import jdk.graal.compiler.core.common.type.TypeReference;
import jdk.graal.compiler.core.test.GraalCompilerTest;
import jdk.graal.compiler.nodes.DeoptimizeNode;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.LogicConstantNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.StructuredGraph.AllowAssumptions;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.vm.ci.meta.DeoptimizationAction;
import jdk.vm.ci.meta.DeoptimizationReason;
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.TriState;

/**
 * Tests {@link ProgramAnalysis} on small programs of static methods, parsed on HotSpot. The callees
 * are never inlined while parsing, so every call stays a call, and only {@code entry} (or
 * {@code virtualEntry}) is open: called from outside with unknown arguments.
 */
public class ProgramAnalysisTest extends GraalCompilerTest {

    /* The program. */

    public static int entry(int x) {
        int a = clamp(x);
        int b = addOne(5);
        int c = addOne(a);
        int d = countDown(10);
        return a + b + c + d;
    }

    /** Returns [0, 100] whatever it is given. */
    @BytecodeParserNeverInline
    static int clamp(int x) {
        if (x < 0) {
            return 0;
        }
        return x > 100 ? 100 : x;
    }

    /** Called with 5 and with [0, 100], so its if never holds and deadHelper is never called. */
    @BytecodeParserNeverInline
    static int addOne(int y) {
        if (y > 1000) {
            return deadHelper(y);
        }
        return y + 1;
    }

    @BytecodeParserNeverInline
    static int deadHelper(int z) {
        return z * 2;
    }

    /** Recursion: its parameter grows from 10 down, and is widened to the constant it compares with. */
    @BytecodeParserNeverInline
    static int countDown(int n) {
        if (n <= 0) {
            return 0;
        }
        return countDown(n - 1);
    }

    /** No call site calls it, so it must be called from somewhere else. */
    @BytecodeParserNeverInline
    static int uncalled(int w) {
        return w;
    }

    /** A call whose callees the test's program does not know: its result is unknown, not bottom. */
    public static int virtualEntry(Object o) {
        int h = o.hashCode();
        return h > 5 ? 1 : 0;
    }

    private static final String[] PROGRAM = {"entry", "clamp", "addOne", "deadHelper", "countDown", "uncalled"};

    @Test
    public void parametersJoinOverCallSites() {
        Run run = new Run(PROGRAM);
        /* addOne(5) and addOne(clamp(x)). */
        assertRange(run.parameter("addOne", 0), 0, 100);
        /* entry's x is unknown, so clamp's is whatever an int can be. */
        assertRange(run.parameter("clamp", 0), Integer.MIN_VALUE, Integer.MAX_VALUE);
    }

    @Test
    public void returnsFlowToCallers() {
        Run run = new Run(PROGRAM);
        assertRange(run.across.get("addOne").returnValue(), 1, 101);
        /*
         * [0, 100] + [1, 101] + [1, 101] + 0: addOne(5) returns [1, 101] too, not 6, since a method
         * has one return value for all its callers (no call contexts).
         */
        assertRange(run.across.get("entry").returnValue(), 2, 302);
        /* Alone, addOne may return whatever deadHelper does. */
        IntegerStamp alone = (IntegerStamp) run.within.get("addOne").returnValue();
        Assert.assertTrue("alone, addOne returns " + alone, alone.lowerBound() < 1 || alone.upperBound() > 101);
    }

    @Test
    public void decidedOnlyAcrossMethods() {
        Run run = new Run(PROGRAM);
        Assert.assertTrue(run.outcome(run.within.get("addOne")).isUnknown());
        Assert.assertTrue(run.outcome(run.across.get("addOne")).isKnown());
        Assert.assertEquals(List.of("deadHelper"), run.neverCalled);
        Assert.assertNull("never called", run.analysis.parameters(run.lookup("deadHelper")));
    }

    @Test
    public void recursionIsWidenedToItsConstants() {
        Run run = new Run(PROGRAM);
        assertRange(run.parameter("countDown", 0), 0, 10);
        assertRange(run.across.get("countDown").returnValue(), 0, 0);
        Assert.assertEquals(1, run.analysis.recursiveComponentCount());
    }

    @Test
    public void openMethods() {
        Run run = new Run(PROGRAM);
        Assert.assertEquals("entry point", run.analysis.openReason(run.lookup("entry")));
        Assert.assertEquals("no call site in the graphs", run.analysis.openReason(run.lookup("uncalled")));
        Assert.assertNull(run.analysis.openReason(run.lookup("addOne")));
        Assert.assertNull("an open method's parameters are unknown", run.parameter("entry", 0));
    }

    @Test
    public void unknownCallees() {
        Run run = new Run("virtualEntry");
        assertRange(run.across.get("virtualEntry").returnValue(), 0, 1);
    }

    @Test
    public void matchesRealRuns() {
        IntegerStamp returned = (IntegerStamp) new Run(PROGRAM).across.get("entry").returnValue();
        Random random = new Random(42);
        int[] fixed = {Integer.MIN_VALUE, -1, 0, 1, 50, 99, 100, 101, 1000, 1001, Integer.MAX_VALUE};
        for (int i = 0; i < fixed.length + 100; i++) {
            int x = i < fixed.length ? fixed[i] : random.nextInt();
            int value = entry(x);
            Assert.assertTrue("entry(" + x + ") returned " + value + ", outside " + returned, returned.contains(value));
        }
    }

    /** The facts change the graph: addOne's if gets a constant condition. */
    @Test
    public void factsFoldTheIf() {
        MethodResult<Stamp> addOne = new Run(PROGRAM).across.get("addOne");
        StructuredGraph graph = addOne.cfg().graph;
        FactApplier.Applied applied = FactApplier.apply(addOne, true, (g, claim) -> g.add(new DeoptimizeNode(DeoptimizationAction.None, DeoptimizationReason.UnreachedCode)));
        Assert.assertEquals(1, applied.foldedIfs());
        Assert.assertTrue(graph.getNodes(IfNode.TYPE).first().condition() instanceof LogicConstantNode);
    }

    /** Reusing the entries of components whose inputs did not change must change nothing. */
    @Test
    public void reuseChangesNothing() {
        Run reused = new Run(PROGRAM);
        ProgramAnalysis.Limits defaults = ProgramAnalysis.Limits.DEFAULT;
        Run redone = new Run(new ProgramAnalysis.Limits(defaults.maxPhases(), defaults.wideningDelay(), defaults.roundsPerRecursiveMethod(), false), PROGRAM);
        for (String name : PROGRAM) {
            Assert.assertEquals(name, redone.analysis.parameters(redone.lookup(name)), reused.analysis.parameters(reused.lookup(name)));
            MethodResult<Stamp> a = redone.across.get(name);
            MethodResult<Stamp> b = reused.across.get(name);
            Assert.assertEquals(name, a == null ? null : a.returnValue(), b == null ? null : b.returnValue());
        }
        Assert.assertEquals(redone.neverCalled, reused.neverCalled);
    }

    @Test
    public void phasesEndWithTheFinalTables() {
        Run run = new Run(PROGRAM);
        List<ProgramAnalysis.Phase> phases = run.analysis.phases();
        Assert.assertEquals("within methods", phases.get(0).name());
        Assert.assertEquals("with the final tables", phases.get(phases.size() - 1).name());
        Assert.assertTrue("phases: " + phases, phases.size() >= 4);
    }

    /**
     * Graal's join takes "always an array" and an interface type to allow nothing, though arrays
     * implement Cloneable: the array clone path of Object.clone looked unreachable until the lattice
     * guarded against it.
     */
    @Test
    public void cloneableArrays() {
        Lattice<Stamp> lattice = StampSemantics.INSTANCE.lattice();
        Stamp cloneable = StampFactory.objectNonNull(TypeReference.createTrustedWithoutAssumptions(getMetaAccess().lookupJavaType(Cloneable.class)));
        Stamp array = ((AbstractObjectStamp) StampFactory.objectNonNull()).asAlwaysArray();
        Assert.assertFalse("cloneable arrays are no arrays: " + lattice.meet(cloneable, array), lattice.isBottom(lattice.meet(cloneable, array)));
        Assert.assertFalse(lattice.isBottom(lattice.meet(array, cloneable)));
    }

    /* Helpers. */

    private static void assertRange(Stamp stamp, long lower, long upper) {
        Assert.assertTrue("not an integer stamp: " + stamp, stamp instanceof IntegerStamp);
        IntegerStamp integerStamp = (IntegerStamp) stamp;
        Assert.assertEquals("lower bound of " + integerStamp, lower, integerStamp.lowerBound());
        Assert.assertEquals("upper bound of " + integerStamp, upper, integerStamp.upperBound());
    }

    /** One run of the analysis on the named methods; the first is open. */
    private final class Run implements ProgramAnalysis.Program, ProgramAnalysis.Listener<Stamp> {

        final List<ResolvedJavaMethod> methods = new ArrayList<>();
        final Map<String, MethodResult<Stamp>> within = new HashMap<>();
        final Map<String, MethodResult<Stamp>> across = new HashMap<>();
        final List<String> neverCalled = new ArrayList<>();
        final ProgramAnalysis<Stamp> analysis;

        Run(String... names) {
            this(ProgramAnalysis.Limits.DEFAULT, names);
        }

        Run(ProgramAnalysis.Limits limits, String... names) {
            for (String name : names) {
                methods.add(lookup(name));
            }
            analysis = new ProgramAnalysis<>(this, StampSemantics.INSTANCE, AnalysisLimits.DEFAULT, limits, this, false);
            analysis.run();
        }

        ResolvedJavaMethod lookup(String name) {
            for (Method method : ProgramAnalysisTest.class.getDeclaredMethods()) {
                if (method.getName().equals(name) && Modifier.isStatic(method.getModifiers())) {
                    return getMetaAccess().lookupJavaMethod(method);
                }
            }
            throw new AssertionError("no method " + name);
        }

        Stamp parameter(String name, int index) {
            return analysis.parameters(lookup(name)).get(index);
        }

        /** The outcome of the method's one if. */
        TriState outcome(MethodResult<Stamp> result) {
            List<IfNode> ifs = result.cfg().graph.getNodes(IfNode.TYPE).snapshot();
            Assert.assertEquals("ifs: " + ifs, 1, ifs.size());
            return result.outcome(ifs.get(0));
        }

        @Override
        public List<ResolvedJavaMethod> methods() {
            return methods;
        }

        @Override
        public String openReason(ResolvedJavaMethod method) {
            return method.equals(methods.get(0)) ? "entry point" : null;
        }

        @Override
        public <T> T withGraph(ResolvedJavaMethod method, Function<StructuredGraph, T> action) {
            return action.apply(parseEager(method, AllowAssumptions.YES));
        }

        @Override
        public Collection<? extends ResolvedJavaMethod> callees(Invoke invoke) {
            if (invoke.callTarget() instanceof MethodCallTargetNode callTarget && callTarget.invokeKind().isDirect()) {
                return List.of(callTarget.targetMethod());
            }
            return null;
        }

        @Override
        public void withinMethod(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<Stamp> result) {
            within.put(method.getName(), result);
        }

        @Override
        public void acrossMethods(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<Stamp> result, MethodEnvironment<Stamp> environment) {
            Assert.assertTrue("analysis of " + method.getName() + " gave up: " + result.incompleteReason(), result.isComplete());
            across.put(method.getName(), result);
        }

        @Override
        public void neverCalled(ResolvedJavaMethod method) {
            neverCalled.add(method.getName());
        }

        @Override
        public void failed(ResolvedJavaMethod method, Throwable failure) {
            throw new AssertionError("analysis of " + method.getName() + " failed", failure);
        }
    }
}
