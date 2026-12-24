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
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

import org.junit.Assert;
import org.junit.Test;

import com.oracle.graal.pointsto.absint.AnalysisLimits;
import com.oracle.graal.pointsto.absint.FieldFacts;
import com.oracle.graal.pointsto.absint.MethodEnvironment;
import com.oracle.graal.pointsto.absint.MethodResult;
import com.oracle.graal.pointsto.absint.ProgramAnalysis;
import com.oracle.graal.pointsto.absint.StampSemantics;

import jdk.graal.compiler.core.common.type.AbstractObjectStamp;
import jdk.graal.compiler.core.common.type.IntegerStamp;
import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.core.test.GraalCompilerTest;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.StructuredGraph.AllowAssumptions;
import jdk.graal.compiler.nodes.java.AccessFieldNode;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.graal.compiler.nodes.java.MonitorEnterNode;
import jdk.graal.compiler.nodes.java.StoreFieldNode;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.TriState;

/**
 * Tests the facts on parameters' fields ({@link FieldFacts}): set by stores, passed to callees,
 * kept across calls whose kill sets don't write the field, and dropped by a call that writes it, a
 * store through another object, a lock, or an open field. The kill sets are worked out here from
 * the graphs: the fields a method and its callees store to, or anything for a lock, a volatile
 * access or an unknown call. Each program's first method is open.
 */
public class FieldFactsTest extends GraalCompilerTest {

    /** Fields of an object passed around; {@code open} stands for a field written from outside. */
    static final class Holder {
        int[] array;
        Object ref;
        int count;
        Object open;
        volatile Object shared;
    }

    private static final Object LOCK = new Object();

    /* A fact that holds: stored in the caller, used in the callee. */

    public static int stores(Holder h, int i) {
        h.array = new int[8];
        h.ref = "set";
        return reads(h, i & 7);
    }

    /** At entry, h.ref is "set" and h.array has length 8, and i is in [0, 7]: both ifs are decided. */
    @BytecodeParserNeverInline
    static int reads(Holder h, int i) {
        if (h.ref == null) {
            return -1;
        }
        if (i < h.array.length) {
            return 1;
        }
        return -2;
    }

    @Test
    public void factHolds() {
        Run run = new Run("stores", "reads");
        Map<FieldFacts.Key, FieldFacts.Fact<Stamp>> atEntry = run.analysis.parameterFields(run.lookup("reads"));
        Assert.assertEquals("facts at entry: " + atEntry, 2, atEntry.size());
        Assert.assertEquals(List.of(TriState.FALSE, TriState.TRUE), run.outcomes("reads"));
        Assert.assertEquals("without facts, nothing is decided", List.of(TriState.UNKNOWN, TriState.UNKNOWN), run.outcomes(run.within, "reads"));
    }

    /* Across a call: kept if the callee writes another field, dropped if it writes this one. */

    public static int keptAcrossCall(Holder h) {
        h.ref = "set";
        countUp(h);
        return checkKept(h);
    }

    @BytecodeParserNeverInline
    static void countUp(Holder h) {
        h.count++;
    }

    @BytecodeParserNeverInline
    static int checkKept(Holder h) {
        return h.ref == null ? -1 : 1;
    }

    public static int droppedByCall(Holder h) {
        h.ref = "set";
        clear(h);
        return checkDropped(h);
    }

    @BytecodeParserNeverInline
    static void clear(Holder h) {
        h.ref = null;
    }

    @BytecodeParserNeverInline
    static int checkDropped(Holder h) {
        return h.ref == null ? -1 : 1;
    }

    @Test
    public void calleeWritesTheField() {
        Run kept = new Run("keptAcrossCall", "countUp", "checkKept");
        Assert.assertEquals(List.of(TriState.FALSE), kept.outcomes("checkKept"));
        Run dropped = new Run("droppedByCall", "clear", "checkDropped");
        Assert.assertTrue("clear writes ref: " + dropped.analysis.parameterFields(dropped.lookup("checkDropped")),
                        dropped.analysis.parameterFields(dropped.lookup("checkDropped")).isEmpty());
        Assert.assertEquals(List.of(TriState.UNKNOWN), dropped.outcomes("checkDropped"));
    }

    /* A store to the same field through another object, which may be the same one. */

    public static int alias(Holder a, Holder b) {
        a.ref = "set";
        b.ref = null;
        return checkAlias(a);
    }

    @BytecodeParserNeverInline
    static int checkAlias(Holder h) {
        return h.ref == null ? -1 : 1;
    }

    @Test
    public void storeThroughAnotherObject() {
        Run run = new Run("alias", "checkAlias");
        Assert.assertEquals(List.of(TriState.UNKNOWN), run.outcomes("checkAlias"));
        /* alias(h, h) must return -1, which a fact kept past b.ref = null would deny. */
        Holder h = new Holder();
        Assert.assertEquals(-1, alias(h, h));
    }

    /* A lock may order this thread with another, which may write the field. */

    public static int lock(Holder h) {
        h.ref = "set";
        synchronized (LOCK) {
            h.count++;
        }
        return checkLock(h);
    }

    @BytecodeParserNeverInline
    static int checkLock(Holder h) {
        return h.ref == null ? -1 : 1;
    }

    public static int lockInCallee(Holder h) {
        h.ref = "set";
        locked(h);
        return checkLockInCallee(h);
    }

    @BytecodeParserNeverInline
    static void locked(Holder h) {
        synchronized (LOCK) {
            h.count++;
        }
    }

    @BytecodeParserNeverInline
    static int checkLockInCallee(Holder h) {
        return h.ref == null ? -1 : 1;
    }

    public static int volatileRead(Holder h) {
        h.ref = "set";
        Object seen = h.shared;
        return checkVolatile(h, seen);
    }

    @BytecodeParserNeverInline
    static int checkVolatile(Holder h, Object seen) {
        return h.ref == null ? -1 : seen == null ? 0 : 1;
    }

    @Test
    public void locksDropEverything() {
        Assert.assertEquals(List.of(TriState.UNKNOWN), new Run("lock", "checkLock").outcomes("checkLock"));
        Assert.assertEquals(List.of(TriState.UNKNOWN), new Run("lockInCallee", "locked", "checkLockInCallee").outcomes("checkLockInCallee"));
        Assert.assertEquals(TriState.UNKNOWN, new Run("volatileRead", "checkVolatile").outcomes("checkVolatile").get(0));
    }

    /* A field written from outside never has facts. */

    public static int openField(Holder h) {
        h.open = "set";
        return checkOpen(h);
    }

    @BytecodeParserNeverInline
    static int checkOpen(Holder h) {
        return h.open == null ? -1 : 1;
    }

    @Test
    public void openFieldsHaveNoFacts() {
        Run run = new Run("openField", "checkOpen");
        Assert.assertTrue(run.analysis.parameterFields(run.lookup("checkOpen")).isEmpty());
        Assert.assertEquals(List.of(TriState.UNKNOWN), run.outcomes("checkOpen"));
    }

    /* Every caller must pass the fact. */

    public static int twoCallers(Holder h, Holder other) {
        h.ref = "set";
        int a = checkJoined(h);
        return a + checkJoined(other);
    }

    @BytecodeParserNeverInline
    static int checkJoined(Holder h) {
        return h.ref == null ? -1 : 1;
    }

    @Test
    public void everyCallerMustPassTheFact() {
        Run run = new Run("twoCallers", "checkJoined");
        Assert.assertEquals(List.of(TriState.UNKNOWN), run.outcomes("checkJoined"));
    }

    /* The oracle's example: Are We Fast Yet's Queens, as it is there. */

    static final class Queens {
        private boolean[] freeMaxs;
        private boolean[] freeRows;
        private boolean[] freeMins;
        private int[] queenRows;

        boolean queens() {
            freeRows = new boolean[8];
            java.util.Arrays.fill(freeRows, true);
            freeMaxs = new boolean[16];
            java.util.Arrays.fill(freeMaxs, true);
            freeMins = new boolean[16];
            java.util.Arrays.fill(freeMins, true);
            queenRows = new int[8];
            java.util.Arrays.fill(queenRows, -1);
            return placeQueen(0);
        }

        @BytecodeParserNeverInline
        boolean placeQueen(final int c) {
            for (int r = 0; r < 8; r++) {
                if (getRowColumn(r, c)) {
                    queenRows[r] = c;
                    setRowColumn(r, c, false);
                    if (c == 7) {
                        return true;
                    }
                    if (placeQueen(c + 1)) {
                        return true;
                    }
                    setRowColumn(r, c, true);
                }
            }
            return false;
        }

        @BytecodeParserNeverInline
        boolean getRowColumn(final int r, final int c) {
            return freeRows[r] && freeMaxs[c + r] && freeMins[c - r + 7];
        }

        @BytecodeParserNeverInline
        void setRowColumn(final int r, final int c, final boolean v) {
            freeRows[r] = v;
            freeMaxs[c + r] = v;
            freeMins[c - r + 7] = v;
        }
    }

    /**
     * Queens: the four arrays are stored in queens(), and nothing placeQueen calls writes the
     * fields, so placeQueen (through its own recursion) and getRowColumn and setRowColumn start
     * with all four non-null and of length 8, 16, 16 and 8; c is in [0, 7] and r in [0, 7], so
     * every index is below its array's length.
     */
    @Test
    public void queens() {
        Run run = new Run(Queens.class, "queens", "placeQueen", "getRowColumn", "setRowColumn", "fillBooleans", "fillInts");
        Map<String, long[]> lengths = Map.of("freeRows", new long[]{8, 8}, "freeMaxs", new long[]{16, 16}, "freeMins", new long[]{16, 16}, "queenRows", new long[]{8, 8});
        for (String method : List.of("placeQueen", "getRowColumn", "setRowColumn")) {
            Map<FieldFacts.Key, FieldFacts.Fact<Stamp>> atEntry = run.analysis.parameterFields(run.lookup(method));
            Map<String, long[]> found = new HashMap<>();
            for (Map.Entry<FieldFacts.Key, FieldFacts.Fact<Stamp>> entry : atEntry.entrySet()) {
                Assert.assertEquals("on this: " + entry, 0, entry.getKey().parameter());
                Stamp value = entry.getValue().value();
                Assert.assertTrue(method + ": " + entry + " is not non-null", value instanceof AbstractObjectStamp object && object.nonNull());
                IntegerStamp length = (IntegerStamp) entry.getValue().length();
                found.put(entry.getKey().field().getName(), new long[]{length.lowerBound(), length.upperBound()});
            }
            for (String field : method.equals("placeQueen") ? lengths.keySet() : List.of("freeRows", "freeMaxs", "freeMins")) {
                Assert.assertArrayEquals(method + " " + field + " in " + atEntry, lengths.get(field), found.get(field));
            }
        }
        IntegerStamp c = (IntegerStamp) run.analysis.parameters(run.lookup("placeQueen")).get(1);
        Assert.assertEquals("c in " + c, 0, c.lowerBound());
        Assert.assertEquals("c in " + c, 7, c.upperBound());
        for (String method : List.of("getRowColumn", "setRowColumn")) {
            for (int parameter : new int[]{1, 2}) {
                IntegerStamp range = (IntegerStamp) run.analysis.parameters(run.lookup(method)).get(parameter);
                Assert.assertTrue(method + " parameter " + parameter + " in " + range, range.lowerBound() >= 0 && range.upperBound() <= 7);
            }
        }
        Assert.assertTrue("loads given facts", run.across.get("getRowColumn").fieldLoads().size() >= 3);
        Assert.assertTrue(new Queens().queens());
    }

    /* Helpers. */

    /** One run of the analysis on the named methods of a class; the first is open. */
    private final class Run implements ProgramAnalysis.Program, ProgramAnalysis.Listener<Stamp> {

        final Class<?> declaring;
        final List<ResolvedJavaMethod> methods = new ArrayList<>();
        final Map<String, MethodResult<Stamp>> within = new HashMap<>();
        final Map<String, MethodResult<Stamp>> across = new HashMap<>();
        final ProgramAnalysis<Stamp> analysis;
        private final Map<ResolvedJavaMethod, Set<ResolvedJavaField>> killSets = new HashMap<>();

        Run(String... names) {
            this(FieldFactsTest.class, names);
        }

        Run(Class<?> declaring, String... names) {
            this.declaring = declaring;
            for (String name : names) {
                methods.add(lookup(name));
            }
            analysis = new ProgramAnalysis<>(this, StampSemantics.INSTANCE, AnalysisLimits.DEFAULT, ProgramAnalysis.Limits.DEFAULT, this, false);
            analysis.run();
        }

        ResolvedJavaMethod lookup(String name) {
            if (name.startsWith("fill")) {
                try {
                    Class<?>[] parameters = name.equals("fillBooleans") ? new Class<?>[]{boolean[].class, boolean.class} : new Class<?>[]{int[].class, int.class};
                    return getMetaAccess().lookupJavaMethod(java.util.Arrays.class.getDeclaredMethod("fill", parameters));
                } catch (NoSuchMethodException e) {
                    throw new AssertionError(e);
                }
            }
            for (Method method : declaring.getDeclaredMethods()) {
                if (method.getName().equals(name) && (declaring != FieldFactsTest.class || Modifier.isStatic(method.getModifiers()))) {
                    return getMetaAccess().lookupJavaMethod(method);
                }
            }
            throw new AssertionError("no method " + name);
        }

        /** The outcomes of the method's ifs, in the order of the graph. */
        List<TriState> outcomes(String name) {
            return outcomes(across, name);
        }

        List<TriState> outcomes(Map<String, MethodResult<Stamp>> results, String name) {
            MethodResult<Stamp> result = results.get(name);
            List<TriState> outcomes = new ArrayList<>();
            for (IfNode ifNode : result.cfg().graph.getNodes(IfNode.TYPE)) {
                outcomes.add(result.outcome(ifNode));
            }
            return outcomes;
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

        /** The test's own fields, except {@code open} (written from outside) and the volatile one. */
        @Override
        public boolean tracksField(ResolvedJavaField field) {
            String holder = field.getDeclaringClass().toJavaName();
            return (holder.endsWith("FieldFactsTest$Holder") || holder.endsWith("FieldFactsTest$Queens")) && !field.getName().equals("open") && !Modifier.isVolatile(field.getModifiers());
        }

        @Override
        public Set<? extends ResolvedJavaField> writes(ResolvedJavaMethod method) {
            return writes(method, new HashSet<>());
        }

        /** The fields a method and what it calls store to; null for a lock, a volatile access or a call it can't follow. */
        private Set<ResolvedJavaField> writes(ResolvedJavaMethod method, Set<ResolvedJavaMethod> visiting) {
            if (killSets.containsKey(method)) {
                return killSets.get(method);
            }
            if (!visiting.add(method)) {
                return Set.of();
            }
            Set<ResolvedJavaField> written = new HashSet<>();
            StructuredGraph graph = parseEager(method, AllowAssumptions.YES);
            for (Node node : graph.getNodes()) {
                if (node instanceof MonitorEnterNode || node instanceof AccessFieldNode access && access.ordersMemoryAccesses()) {
                    written = null;
                    break;
                }
                if (node instanceof StoreFieldNode store) {
                    written.add(store.field());
                } else if (node instanceof Invoke invoke) {
                    Collection<? extends ResolvedJavaMethod> callees = callees(invoke);
                    if (callees == null) {
                        written = null;
                        break;
                    }
                    for (ResolvedJavaMethod callee : callees) {
                        Set<ResolvedJavaField> calleeWrites = writes(callee, visiting);
                        if (calleeWrites == null) {
                            written = null;
                            break;
                        }
                        written.addAll(calleeWrites);
                    }
                    if (written == null) {
                        break;
                    }
                }
            }
            visiting.remove(method);
            killSets.put(method, written);
            return written;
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
        public void failed(ResolvedJavaMethod method, Throwable failure) {
            throw new AssertionError("analysis of " + method.getName() + " failed", failure);
        }
    }
}
