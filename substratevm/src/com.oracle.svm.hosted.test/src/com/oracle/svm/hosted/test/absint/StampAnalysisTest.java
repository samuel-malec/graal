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

import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Random;
import java.util.concurrent.ConcurrentHashMap;

import org.junit.Assert;
import org.junit.Test;

import com.oracle.graal.pointsto.absint.AnalysisLimits;
import com.oracle.graal.pointsto.absint.MethodAnalysis;
import com.oracle.graal.pointsto.absint.MethodEnvironment;
import com.oracle.graal.pointsto.absint.MethodResult;
import com.oracle.graal.pointsto.absint.StampSemantics;

import jdk.graal.compiler.core.common.type.IntegerStamp;
import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.core.test.GraalCompilerTest;
import jdk.graal.compiler.nodes.BinaryOpLogicNode;
import jdk.graal.compiler.nodes.ConstantNode;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.NodeView;
import jdk.graal.compiler.nodes.ParameterNode;
import jdk.graal.compiler.nodes.ProfileData.BranchProbabilityData;
import jdk.graal.compiler.nodes.ShortCircuitOrNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.StructuredGraph.AllowAssumptions;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.calc.IntegerLessThanNode;
import jdk.vm.ci.meta.JavaConstant;
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.TriState;

/**
 * Tests {@link MethodAnalysis} with {@link StampSemantics} on small methods. Each test checks what
 * the analysis finds, and, where the method takes ints, that every value the method really returns
 * on a set of inputs is within the return value the analysis found.
 */
public class StampAnalysisTest extends GraalCompilerTest {

    /* The methods analyzed. A constant used in an asserted condition appears nowhere else. */

    public static int maskPlusOne(int x) {
        return (x & 0xF) + 1;
    }

    public static int overflowAtMax(int x) {
        if (x == Integer.MAX_VALUE) {
            return x + 1;
        }
        return 0;
    }

    public static int contradiction(int x) {
        if (x > 5) {
            if (x < 3) {
                return 1;
            }
            return 2;
        }
        return 3;
    }

    public static int countToHundred() {
        int i = 0;
        while (i < 100) {
            i++;
        }
        return i;
    }

    public static int countTo(int n) {
        int i = 0;
        while (i < n) {
            i++;
        }
        return i;
    }

    public static int stepPastTen() {
        int i = 0;
        while (i < 10) {
            i += 3;
        }
        return i;
    }

    /*
     * The dead branches return a value no other path returns, so the return value shows whether the
     * analysis found them dead. (An accumulator such as sum += i would not: after widening the sum
     * may overflow, so intervals rightly give it the whole int range.)
     */

    public static int deadInLoop(int[] values) {
        for (int i = 0; i < 10; i++) {
            if (i >= 11) {
                return -1;
            }
            values[0] += i;
        }
        return 1;
    }

    public static int nestedLoops(int[] values) {
        for (int i = 0; i < 10; i++) {
            for (int j = 0; j < i; j++) {
                if (j >= 9) {
                    return -1;
                }
                values[0]++;
            }
        }
        return 1;
    }

    public static int compareWithHundred(int x, int y) {
        if (x > 100) {
            return 1;
        }
        return y;
    }

    public static int switchCases(int x) {
        switch (x) {
            case 1:
                return x + 10;
            case 2:
                return x + 20;
            case 3:
                return x + 30;
            default:
                return 0;
        }
    }

    public static int eitherSide(int x) {
        if (x < 0 || x > 10) {
            return 0;
        }
        if (x > 20) {
            return -1;
        }
        return x;
    }

    public static int positiveQuotient(int x, int y) {
        if (y > 0 && x >= 0) {
            return x / y;
        }
        return 0;
    }

    public static long longSteps() {
        long i = 0;
        while (i < 1_000_000_000_000L) {
            i += 7;
        }
        return i;
    }

    public static int neverStops(int x) {
        int i = x;
        while (true) {
            i = i * 3 + 1;
            if (i == 7) {
                return i;
            }
        }
    }

    public static int objectsAndExceptions(Object[] array, int index) {
        try {
            synchronized (array) {
                Object element = array[index];
                return element == null ? -1 : element.hashCode() & 0xFF;
            }
        } catch (ArrayIndexOutOfBoundsException e) {
            return -2;
        }
    }

    /* The tests. */

    @Test
    public void arithmetic() {
        assertRange(analyze("maskPlusOne").returnValue(), 1, 16);
        assertSound("maskPlusOne");
    }

    @Test
    public void overflowWraps() {
        /* x + 1 for x == MAX_VALUE is MIN_VALUE in Java; the old interval domain got this wrong. */
        assertRange(analyze("overflowAtMax").returnValue(), Integer.MIN_VALUE, 0);
        assertSound("overflowAtMax");
    }

    @Test
    public void contradictoryBranch() {
        MethodResult<Stamp> result = analyze("contradiction");
        assertDecided(result.outcome(onlyIfComparingWith(result, 3)));
        /* The return of 1 is unreachable. */
        assertRange(result.returnValue(), 2, 3);
        assertSound("contradiction");
    }

    @Test
    public void loopExitValue() {
        /* Widening stops at the constant 100, and the exit condition makes it exact. */
        MethodResult<Stamp> result = analyze("countToHundred");
        assertRange(result.returnValue(), 100, 100);
        /* Two rounds join, the third widens to [0, 100], the fourth confirms it. */
        assertRounds(result, 4);
        assertSound("countToHundred");
    }

    @Test
    public void loopWithUnknownBound() {
        MethodResult<Stamp> result = analyze("countTo");
        assertRange(result.returnValue(), 0, Integer.MAX_VALUE);
        /* With no constant to stop at, widening goes to MAX_VALUE at once, not one bit per round. */
        assertRounds(result, 4);
        assertSound("countTo", -5, 0, 1, 7, 1000);
    }

    @Test
    public void narrowingRecoversBound() {
        /* Widening gives up on the bound (12 is no constant), narrowing finds [10, 12] again. */
        MethodResult<Stamp> result = analyze("stepPastTen");
        assertRange(result.returnValue(), 10, 12);
        /* Two joins, a widening to the constant 10, one to MAX_VALUE, and the stable round. */
        assertRounds(result, 5);
        assertSound("stepPastTen");
    }

    /*
     * javac turns "if (i >= 11) { body }" into a jump on i < 11, so in the IR the dead body may be
     * either successor. These tests check that the if is decided, and that the dead body's effect
     * does not show in the return value.
     */

    @Test
    public void deadBranchInLoop() {
        MethodResult<Stamp> result = analyze("deadInLoop");
        assertDecided(result.outcome(onlyIfComparingWith(result, 11)));
        assertRange(result.returnValue(), 1, 1);
    }

    @Test
    public void innerLoopBoundedByOuter() {
        /* j < i <= 9, so j <= 8 and j >= 9 never holds. */
        MethodResult<Stamp> result = analyze("nestedLoops");
        assertDecided(result.outcome(onlyIfComparingWith(result, 9)));
        assertRange(result.returnValue(), 1, 1);
    }

    /**
     * Graal's parser does not produce short-circuit ors here, so this test makes one: the method's
     * {@code x > 100} becomes {@code x > 100 || y > 100}. Where the or is false, both sides are
     * false, so {@code y <= 100} there.
     */
    @Test
    public void shortCircuitOr() {
        StructuredGraph graph = parseEager("compareWithHundred", AllowAssumptions.YES);
        IfNode ifNode = graph.getNodes(IfNode.TYPE).first();
        ParameterNode y = graph.getParameter(1);
        LogicNode yAboveHundred = graph.addOrUniqueWithInputs(IntegerLessThanNode.create(ConstantNode.forInt(100), y, NodeView.DEFAULT));
        LogicNode or = graph.addOrUniqueWithInputs(ShortCircuitOrNode.create(ifNode.condition(), false, yAboveHundred, false, BranchProbabilityData.unknown()));
        Assert.assertTrue("not a short-circuit or: " + or, or instanceof ShortCircuitOrNode);
        ifNode.setCondition(or);

        MethodResult<Stamp> result = new MethodAnalysis<>(graph, StampSemantics.INSTANCE, MethodEnvironment.unknown(), AnalysisLimits.DEFAULT).run();
        Assert.assertTrue(result.incompleteReason(), result.isComplete());
        IntegerStamp whenFalse = (IntegerStamp) result.valueAtEntry(y, result.cfg().blockFor(ifNode.falseSuccessor()));
        Assert.assertTrue("y <= 100 where the or is false: " + whenFalse, whenFalse.upperBound() <= 100);
        IntegerStamp whenTrue = (IntegerStamp) result.valueAtEntry(y, result.cfg().blockFor(ifNode.trueSuccessor()));
        Assert.assertTrue("nothing is known about y where the or is true: " + whenTrue, whenTrue.isUnrestricted());
    }

    @Test
    public void switchKeys() {
        assertRange(analyze("switchCases").returnValue(), 0, 33);
        assertSound("switchCases");
    }

    @Test
    public void disjunction() {
        /* Graal parses x < 0 || x > 10 into one unsigned comparison and already folds x > 20. */
        assertRange(analyze("eitherSide").returnValue(), 0, 10);
        assertSound("eitherSide");
    }

    @Test
    public void division() {
        assertRange(analyze("positiveQuotient").returnValue(), 0, Integer.MAX_VALUE);
        assertSound("positiveQuotient");
    }

    @Test
    public void longLoop() {
        assertRange(analyze("longSteps").returnValue(), 1_000_000_000_000L, 1_000_000_000_006L);
    }

    @Test
    public void wideningTerminates() {
        assertRange(analyze("neverStops").returnValue(), 7, 7);
    }

    @Test
    public void exceptionsAndMonitors() {
        MethodResult<Stamp> result = analyze("objectsAndExceptions");
        IntegerStamp returned = (IntegerStamp) result.returnValue();
        Assert.assertTrue("returns at least -2: " + returned, returned.lowerBound() >= -2);
        Assert.assertTrue("returns at most 255: " + returned, returned.upperBound() <= 255);
    }

    /**
     * Runs the analysis on every method of a few JDK classes, for the variety of nodes small tests
     * don't have. The analysis must not fail, and must not give up on more than a few methods.
     */
    @Test
    public void jdkMethods() {
        int analyzed = 0;
        int incomplete = 0;
        List<String> gaveUp = new ArrayList<>();
        for (Class<?> c : new Class<?>[]{String.class, ArrayList.class, HashMap.class, ConcurrentHashMap.class, BigInteger.class, Integer.class, Long.class, Character.class}) {
            for (Method method : c.getDeclaredMethods()) {
                ResolvedJavaMethod resolved = getMetaAccess().lookupJavaMethod(method);
                if (!resolved.hasBytecodes()) {
                    continue;
                }
                StructuredGraph graph = parseEager(resolved, AllowAssumptions.YES);
                MethodResult<Stamp> result;
                try {
                    result = new MethodAnalysis<>(graph, StampSemantics.INSTANCE, MethodEnvironment.unknown(), AnalysisLimits.DEFAULT).run();
                } catch (Throwable t) {
                    throw new AssertionError("analysis of " + resolved.format("%H.%n(%p)") + " failed", t);
                }
                analyzed++;
                if (!result.isComplete()) {
                    incomplete++;
                    gaveUp.add(resolved.format("%H.%n(%p)") + ": " + result.incompleteReason());
                }
            }
        }
        Assert.assertTrue("analyzed only " + analyzed + " methods", analyzed > 500);
        Assert.assertTrue("gave up on " + incomplete + " of " + analyzed + " methods: " + gaveUp, incomplete * 100 <= analyzed);
    }

    /* Helpers. */

    private MethodResult<Stamp> analyze(String name) {
        StructuredGraph graph = parseEager(name, AllowAssumptions.YES);
        MethodResult<Stamp> result = new MethodAnalysis<>(graph, StampSemantics.INSTANCE, MethodEnvironment.unknown(), AnalysisLimits.DEFAULT).run();
        Assert.assertTrue("analysis of " + name + " gave up: " + result.incompleteReason(), result.isComplete());
        return result;
    }

    private static void assertRounds(MethodResult<Stamp> result, int most) {
        Assert.assertTrue("the loop needed " + result.maxLoopRounds() + " rounds, expected at most " + most, result.maxLoopRounds() <= most);
    }

    private static void assertDecided(TriState outcome) {
        Assert.assertTrue("the if should always go the same way", outcome.isKnown());
    }

    private static void assertRange(Stamp stamp, long lower, long upper) {
        Assert.assertTrue("not an integer stamp: " + stamp, stamp instanceof IntegerStamp);
        IntegerStamp integerStamp = (IntegerStamp) stamp;
        Assert.assertEquals("lower bound of " + integerStamp, lower, integerStamp.lowerBound());
        Assert.assertEquals("upper bound of " + integerStamp, upper, integerStamp.upperBound());
    }

    /** The one if whose condition compares with {@code constant}. */
    private static IfNode onlyIfComparingWith(MethodResult<Stamp> result, long constant) {
        List<IfNode> found = new ArrayList<>();
        for (IfNode ifNode : result.cfg().graph.getNodes(IfNode.TYPE)) {
            if (ifNode.condition() instanceof BinaryOpLogicNode compare && (isConstant(compare.getX(), constant) || isConstant(compare.getY(), constant))) {
                found.add(ifNode);
            }
        }
        Assert.assertEquals("ifs comparing with " + constant + ": " + found, 1, found.size());
        return found.get(0);
    }

    private static boolean isConstant(ValueNode node, long value) {
        JavaConstant constant = node.asJavaConstant();
        return constant != null && constant.getJavaKind().isNumericInteger() && constant.asLong() == value;
    }

    private static final int[] INPUTS = inputs();

    private static int[] inputs() {
        int[] fixed = {Integer.MIN_VALUE, Integer.MIN_VALUE + 1, -1001, -100, -11, -10, -2, -1, 0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 20, 21, 99, 100, 101, 1000,
                        Integer.MAX_VALUE - 1, Integer.MAX_VALUE};
        Random random = new Random(42);
        int[] all = new int[fixed.length + 40];
        System.arraycopy(fixed, 0, all, 0, fixed.length);
        for (int i = fixed.length; i < all.length; i++) {
            all[i] = random.nextInt();
        }
        return all;
    }

    /** Checks the return value against real runs on {@link #INPUTS}, or the given inputs. */
    private void assertSound(String name, int... inputs) {
        int[] values = inputs.length == 0 ? INPUTS : inputs;
        Stamp returned = analyze(name).returnValue();
        IntegerStamp bounds = (IntegerStamp) returned;
        Method method = staticMethod(name);
        int parameters = method.getParameterCount();
        if (parameters == 0) {
            assertReturnWithin(bounds, method);
        } else if (parameters == 1) {
            for (int x : values) {
                assertReturnWithin(bounds, method, x);
            }
        } else {
            for (int x : values) {
                for (int y : values) {
                    assertReturnWithin(bounds, method, x, y);
                }
            }
        }
    }

    private static void assertReturnWithin(IntegerStamp bounds, Method method, Object... arguments) {
        Object value;
        try {
            value = method.invoke(null, arguments);
        } catch (InvocationTargetException e) {
            /* Throwing is not returning: nothing to check. */
            return;
        } catch (IllegalAccessException e) {
            throw new AssertionError(e);
        }
        long returned = ((Number) value).longValue();
        Assert.assertTrue(method.getName() + Arrays.toString(arguments) + " returned " + returned + ", outside " + bounds, bounds.contains(returned));
    }

    private static Method staticMethod(String name) {
        for (Method method : StampAnalysisTest.class.getDeclaredMethods()) {
            if (method.getName().equals(name) && Modifier.isStatic(method.getModifiers())) {
                return method;
            }
        }
        throw new AssertionError("no method " + name);
    }
}
