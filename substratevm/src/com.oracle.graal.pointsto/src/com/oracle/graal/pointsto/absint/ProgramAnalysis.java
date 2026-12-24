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
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.atomic.LongAdder;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.function.IntConsumer;
import java.util.stream.IntStream;

import org.graalvm.collections.EconomicMap;
import org.graalvm.collections.Equivalence;

import jdk.graal.compiler.debug.GraalError;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.CallTargetNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.ParameterNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.ResolvedJavaMethod;

/**
 * Abstract interpretation of a whole program: {@link MethodAnalysis} of every method, told what
 * the rest of the program says about its parameters and the calls it makes.
 * <p>
 * Two tables carry that between methods. The parameter table has, for each method, the values its
 * parameters can arrive with: the join over every call site that can call it, or "never called"
 * when no such call site runs. The return table has the value each method can return. There are no
 * call contexts: a method has one entry in each table, shared by all its callers.
 * <p>
 * The tables depend on each other, so they are computed in alternating phases ({@link #run}). Each
 * phase starts its table over from bottom and takes the other table as it is. The return phase goes
 * through the call graph callees first, the parameter phase callers first, so a method is analyzed
 * once per phase, except in recursion: the methods of one strongly connected component of the call
 * graph are analyzed again, in rounds, until their entries stop growing, joining for
 * {@link Limits#wideningDelay()} changes and widening after that. Components at the same depth do
 * not depend on each other, and the methods of one round only read what earlier rounds wrote, so
 * both run in parallel. The arguments a method receives are joined in a fixed order (by caller and
 * call site), because a join of object stamps can depend on the order (Graal's meet of interface
 * types is not associative), so the result does not depend on the threads.
 * A component whose inputs are those of the last phase of the same kind takes its entries from
 * then ({@link Limits#reuse()}), so later phases cost only what still changes.
 * <p>
 * Why phases rather than one fixpoint over both tables: starting from bottom, every call to a
 * method not analyzed yet would look like it never returns, so the rest of the caller would look
 * unreachable, and the caller would be analyzed again once for each call it gets to.
 * <p>
 * Every phase is sound if the table it takes is. A parameter phase's values cover every call that
 * can happen when calls return within the return table, and a return phase's values cover every
 * return when calls start within the parameter table. Monotonicity is not needed for this, so the
 * final tables are sound whichever phase ran last.
 * <p>
 * All of it rests on {@link Program#openReason}: a method that can be called from somewhere other
 * than the call sites in the graphs (a root, a method called through reflection or from native
 * code) must have a reason, and then its parameters are unknown.
 */
public final class ProgramAnalysis<V> {

    /** The program to analyze: its methods, their graphs and their calls. */
    public interface Program {

        /** The methods that can run, in an order that does not depend on hashing or threads. */
        List<? extends ResolvedJavaMethod> methods();

        /**
         * Why {@code method} can be called from somewhere other than the call sites in the graphs of
         * {@link #methods()}, or null if it cannot. Such an open method gets unknown parameters.
         */
        String openReason(ResolvedJavaMethod method);

        /** Runs {@code action} on a new copy of {@code method}'s graph and returns what it returns. */
        <T> T withGraph(ResolvedJavaMethod method, Function<StructuredGraph, T> action);

        /**
         * The methods {@code invoke} can call: all of them, maybe more. Null if they are not known;
         * then the call's result is unknown, and every method it can call must be open. A callee
         * outside {@link #methods()} makes the call's result unknown too.
         */
        Collection<? extends ResolvedJavaMethod> callees(Invoke invoke);

        /** Whether {@code field} can have field facts ({@link MethodEnvironment#tracksField}); none by default. */
        default boolean tracksField(ResolvedJavaField field) {
            return false;
        }

        /**
         * The fields a call to {@code method} may write, itself or through what it calls: its kill
         * set. Null if it may write anything, which is the default.
         */
        default Set<? extends ResolvedJavaField> writes(ResolvedJavaMethod method) {
            return null;
        }
    }

    /**
     * Told what the analysis finds, method by method. With a parallel analysis, it is called from
     * several threads at once.
     */
    public interface Listener<V> {

        /** {@code method} analyzed alone: nothing known about its parameters and calls. */
        default void withinMethod(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<V> result) {
        }

        /** {@code method} analyzed with the final tables, which {@code environment} answers from. */
        default void acrossMethods(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<V> result, MethodEnvironment<V> environment) {
        }

        /** No call site that can call {@code method} ever runs, so the method never runs. */
        default void neverCalled(ResolvedJavaMethod method) {
        }

        /** {@code method}'s analysis threw: a bug. From then on, nothing is known about it. */
        default void failed(ResolvedJavaMethod method, Throwable failure) {
        }
    }

    /**
     * Limits on the work across methods.
     *
     * @param maxPhases phases after the first analysis of each method alone; the tables are sound
     *            after any number of them
     * @param wideningDelay how many times an entry may grow inside recursion before it is widened
     * @param roundsPerRecursiveMethod analyses per method of a recursive component in one phase,
     *            after which the component's entries become unknown
     * @param reuse whether a component whose inputs are those of the last phase of the same kind
     *            takes its entries from then instead of being analyzed again. Its analyses would be
     *            the same, so this changes no result, only the cost; false is for checking that
     */
    public record Limits(int maxPhases, int wideningDelay, int roundsPerRecursiveMethod, boolean reuse) {

        public static final Limits DEFAULT = new Limits(12, 2, 20, true);

        public Limits {
            GraalError.guarantee(maxPhases >= 1 && wideningDelay >= 0 && roundsPerRecursiveMethod >= 1, "invalid limits %s %s %s", maxPhases, wideningDelay, roundsPerRecursiveMethod);
        }
    }

    /**
     * One step of {@link #run}: which table it computed, how many method analyses it ran, how long it
     * took, and how many entries of its table came out different from the last time the table was
     * computed (all of them the first time, -1 for a step that computes no table), with a few
     * examples.
     */
    public record Phase(String name, long analyses, long nanos, int changedEntries, List<String> examples) {
        public boolean changed() {
            return changedEntries != 0;
        }
    }

    private static final int[] NO_METHODS = new int[0];

    private final Program program;
    private final ValueSemantics<V> semantics;
    private final Lattice<V> lattice;
    private final AnalysisLimits methodLimits;
    private final Limits limits;
    private final Listener<V> listener;
    private final boolean parallel;

    private final Info<V>[] infos;
    private final EconomicMap<ResolvedJavaMethod, Info<V>> byMethod;
    private final LongAdder analyses = new LongAdder();
    private final List<Phase> phases = new ArrayList<>();
    private final EconomicMap<String, Integer> openReasons = EconomicMap.create();

    /** Strongly connected components of the call graph, callees before callers. */
    private int[][] components;
    private boolean[] recursive;
    /** Components by depth: callees first for the return phase, callers first for the parameter one. */
    private int[][] returnLevels;
    private int[][] parameterLevels;
    private int callSites;
    private int neverCalled;
    private String stopReason;
    private boolean ran;

    @SuppressWarnings("unchecked")
    public ProgramAnalysis(Program program, ValueSemantics<V> semantics, AnalysisLimits methodLimits, Limits limits, Listener<V> listener, boolean parallel) {
        this.program = program;
        this.semantics = semantics;
        this.lattice = semantics.lattice();
        this.methodLimits = methodLimits;
        this.limits = limits;
        this.listener = listener;
        this.parallel = parallel;
        List<? extends ResolvedJavaMethod> methods = program.methods();
        infos = (Info<V>[]) new Info<?>[methods.size()];
        byMethod = EconomicMap.create(Equivalence.DEFAULT, methods.size());
        for (int i = 0; i < infos.length; i++) {
            Info<V> info = new Info<>(i, methods.get(i));
            infos[i] = info;
            GraalError.guarantee(byMethod.put(info.method, info) == null, "%s is listed twice", info.method);
        }
    }

    /**
     * Analyzes every method alone, then alternates return and parameter phases until a table comes
     * out as it was the last time, or the same entries of a table changed as the last time, or
     * {@link Limits#maxPhases()} phases ran, then analyzes every method that can be called once more
     * with the final tables. It can run only once.
     */
    public void run() {
        GraalError.guarantee(!ran, "the analysis already ran");
        ran = true;

        long start = System.nanoTime();
        forEachMethod(this::analyzeAlone);
        phases.add(new Phase("within methods", analyses.sumThenReset(), System.nanoTime() - start, -1, List.of()));
        connect();

        /* Before the first parameter phase, every method counts as called with unknown parameters. */
        for (Info<V> info : infos) {
            info.parameters = unknownParameters(info);
        }
        Object[] lastReturns = null;
        Object[] lastParameters = null;
        BitSet lastChangedReturns = null;
        BitSet lastChangedParameters = null;
        boolean returnsNext = true;
        stopReason = "after " + limits.maxPhases() + " phases";
        for (int i = 0; i < limits.maxPhases(); i++) {
            long phaseStart = System.nanoTime();
            List<String> examples = new ArrayList<>();
            BitSet changed = new BitSet();
            boolean stagnant;
            if (returnsNext) {
                startReturnPhase();
                forEachLevel(returnLevels, this::returnComponent);
                endReturnPhase();
                Object[] now = returnSnapshot();
                differences(lastReturns, now, examples, changed);
                lastReturns = now;
                stagnant = changed.equals(lastChangedReturns);
                lastChangedReturns = changed;
            } else {
                startParameterPhase();
                forEachLevel(parameterLevels, this::parameterComponent);
                Object[] now = parameterSnapshot();
                differences(lastParameters, now, examples, changed);
                lastParameters = now;
                stagnant = changed.equals(lastChangedParameters);
                lastChangedParameters = changed;
            }
            phases.add(new Phase(returnsNext ? "returns" : "parameters", analyses.sumThenReset(), System.nanoTime() - phaseStart, changed.cardinality(), examples));
            if (changed.isEmpty()) {
                /* The next phase would take the same table as last time, so it would change nothing. */
                stopReason = "nothing changed";
                break;
            }
            if (stagnant) {
                /*
                 * The same entries changed as in the last phase of this kind: a value that keeps
                 * creeping (one bound moving by 1 per phase, from a widened end of its range) or
                 * going back and forth. More phases would only repeat that; every table is sound.
                 */
                stopReason = "the same entries changed as in the last phase of this kind";
                break;
            }
            returnsNext = !returnsNext;
        }

        long finalStart = System.nanoTime();
        for (Info<V> info : infos) {
            if (info.parameters == null) {
                neverCalled++;
            }
        }
        forEachMethod(this::analyzeFinal);
        phases.add(new Phase("with the final tables", analyses.sumThenReset(), System.nanoTime() - finalStart, -1, List.of()));
    }

    /* What the analysis found, once it ran. */

    /** What {@link #run} did, step by step. */
    public List<Phase> phases() {
        return Collections.unmodifiableList(phases);
    }

    /** Why the phases stopped: nothing changed, the same entries changed twice, or the limit. */
    public String stopReason() {
        return stopReason;
    }

    /** How many methods are open, by reason. */
    public EconomicMap<String, Integer> openReasons() {
        return openReasons;
    }

    /** Why {@code method} is open, or null if it isn't. */
    public String openReason(ResolvedJavaMethod method) {
        return info(method).openReason;
    }

    /**
     * The values {@code method}'s parameters can arrive with, receiver first; an element is null if
     * unknown. Null if the method is never called.
     */
    public List<V> parameters(ResolvedJavaMethod method) {
        return info(method).parameters;
    }

    /**
     * The facts on {@code method}'s parameters' fields when it starts ({@link FieldFacts}): those
     * every call passes. Empty if none, or if the method is never called.
     */
    public Map<FieldFacts.Key, FieldFacts.Fact<V>> parameterFields(ResolvedJavaMethod method) {
        return info(method).fields;
    }

    /** The methods with a call site that can call {@code method}. */
    public List<ResolvedJavaMethod> callers(ResolvedJavaMethod method) {
        List<ResolvedJavaMethod> callers = new ArrayList<>();
        for (int caller : info(method).callers) {
            callers.add(infos[caller].method);
        }
        return callers;
    }

    /**
     * Where {@code other}, an analysis of the same program, ended with different tables: a few
     * entries, described, and how many more. For checking that {@link Limits#reuse()} and the
     * threads change nothing.
     */
    public List<String> tableDifferences(ProgramAnalysis<V> other) {
        List<String> differences = new ArrayList<>();
        int count = 0;
        for (int i = 0; i < infos.length; i++) {
            Info<V> a = infos[i];
            Info<V> b = other.infos[i];
            GraalError.guarantee(a.method.equals(b.method), "not the same program: %s and %s", a.method, b.method);
            String name = a.method.format("%H.%n(%p)");
            if (!Objects.equals(entry(a), entry(b))) {
                if (count++ < 5) {
                    differences.add(name + " parameters " + entry(a) + " and " + entry(b));
                }
            }
            if (!Objects.equals(returnEntry(a), returnEntry(b))) {
                if (count++ < 5) {
                    differences.add(name + " returns " + returnEntry(a) + " and " + returnEntry(b));
                }
            }
        }
        if (count > 5) {
            differences.add((count - 5) + " more");
        }
        return differences;
    }

    public int methodCount() {
        return infos.length;
    }

    public int callSiteCount() {
        return callSites;
    }

    public int neverCalledCount() {
        return neverCalled;
    }

    /** How many strongly connected components of the call graph contain recursion. */
    public int recursiveComponentCount() {
        int count = 0;
        for (boolean value : recursive) {
            count += value ? 1 : 0;
        }
        return count;
    }

    /** The number of methods in the largest recursive component. */
    public int largestRecursiveComponent() {
        int largest = 0;
        for (int c = 0; c < components.length; c++) {
            if (recursive[c]) {
                largest = Math.max(largest, components[c].length);
            }
        }
        return largest;
    }

    private Info<V> info(ResolvedJavaMethod method) {
        Info<V> info = byMethod.get(method);
        GraalError.guarantee(info != null, "%s is not one of the program's methods", method);
        return info;
    }

    /* Analyzing one method. */

    /** The first analysis of a method, alone. It also records the method's call sites. */
    private void analyzeAlone(Info<V> info) {
        program.withGraph(info.method, graph -> {
            List<Invoke> invokes = invokes(graph);
            CallSite[] sites = new CallSite[invokes.size()];
            for (int i = 0; i < sites.length; i++) {
                sites[i] = callSite(invokes.get(i));
            }
            info.callSites = sites;
            info.thresholds = WideningThresholds.of(graph);
            analyses.increment();
            try {
                MethodResult<V> result = new MethodAnalysis<>(graph, semantics, MethodEnvironment.unknown(), methodLimits).run();
                listener.withinMethod(info.method, graph, result);
            } catch (Throwable t) {
                fail(info, t);
            }
            return null;
        });
    }

    private CallSite callSite(Invoke invoke) {
        CallTargetNode callTarget = invoke.callTarget();
        int arguments = callTarget == null ? 0 : callTarget.arguments().size();
        Collection<? extends ResolvedJavaMethod> callees = program.callees(invoke);
        if (callees == null || callees.isEmpty()) {
            /* An empty set means the call can't run; not knowing why, the result is just unknown. */
            return new CallSite(invoke.getTargetMethod(), NO_METHODS, true, arguments);
        }
        int[] indices = new int[callees.size()];
        int count = 0;
        boolean outside = false;
        for (ResolvedJavaMethod callee : callees) {
            Info<V> target = byMethod.get(callee);
            if (target == null) {
                outside = true;
            } else {
                indices[count++] = target.index;
            }
        }
        return new CallSite(invoke.getTargetMethod(), distinct(indices, count), outside, arguments);
    }

    /** An analysis with the current tables. Null if it threw. */
    private Analyzed<V> analyze(Info<V> info, StructuredGraph graph) {
        List<Invoke> invokes = invokes(graph);
        GraalError.guarantee(invokes.size() == info.callSites.length, "the graph of %s has %s calls, %s the first time", info.method, invokes.size(), info.callSites.length);
        EconomicMap<Node, CallSite> sites = EconomicMap.create(Equivalence.IDENTITY, invokes.size());
        for (int i = 0; i < invokes.size(); i++) {
            Invoke invoke = invokes.get(i);
            CallSite site = info.callSites[i];
            GraalError.guarantee(Objects.equals(invoke.getTargetMethod(), site.target()), "call %s of %s calls %s, %s the first time", i, info.method, invoke.getTargetMethod(), site.target());
            sites.put(invoke.asNode(), site);
        }
        Environment environment = new Environment(info, sites);
        analyses.increment();
        try {
            return new Analyzed<>(invokes, new MethodAnalysis<>(graph, semantics, environment, methodLimits).run(), environment);
        } catch (Throwable t) {
            fail(info, t);
            return null;
        }
    }

    private void fail(Info<V> info, Throwable t) {
        info.failed = true;
        listener.failed(info.method, t);
    }

    private static List<Invoke> invokes(StructuredGraph graph) {
        List<Invoke> invokes = new ArrayList<>();
        for (Node node : graph.getNodes()) {
            if (node instanceof Invoke invoke) {
                invokes.add(invoke);
            }
        }
        return invokes;
    }

    /** What the environment of a method's analysis answers, from the current tables. */
    private final class Environment implements MethodEnvironment<V> {

        private final Info<V> info;
        private final EconomicMap<Node, CallSite> sites;

        Environment(Info<V> info, EconomicMap<Node, CallSite> sites) {
            this.info = info;
            this.sites = sites;
        }

        @Override
        public V parameter(ParameterNode parameter) {
            List<V> values = info.parameters;
            if (info.openReason != null || values == null || parameter.index() >= values.size()) {
                return null;
            }
            return values.get(parameter.index());
        }

        @Override
        public boolean tracksField(ResolvedJavaField field) {
            return program.tracksField(field);
        }

        @Override
        public Map<FieldFacts.Key, FieldFacts.Fact<V>> fieldsAtEntry() {
            return info.openReason != null || info.parameters == null ? Map.of() : info.fields;
        }

        @Override
        public Set<? extends ResolvedJavaField> invokeWrites(Invoke invoke) {
            CallSite site = sites.get(invoke.asNode());
            if (site == null || site.unknown()) {
                return null;
            }
            Set<ResolvedJavaField> all = new HashSet<>();
            for (int callee : site.callees()) {
                Set<? extends ResolvedJavaField> writes = program.writes(infos[callee].method);
                if (writes == null) {
                    return null;
                }
                all.addAll(writes);
            }
            return all;
        }

        @Override
        public V invokeResult(Invoke invoke) {
            CallSite site = sites.get(invoke.asNode());
            if (site == null || site.unknown()) {
                return null;
            }
            V value = semantics.bottom(invoke.asNode());
            for (int callee : site.callees()) {
                Info<V> target = infos[callee];
                if (target.returnUnknown) {
                    return null;
                }
                if (target.returned != null) {
                    value = lattice.join(value, target.returned);
                }
            }
            return value;
        }

        @Override
        public boolean invokeReturns(Invoke invoke) {
            CallSite site = sites.get(invoke.asNode());
            if (site == null || site.unknown()) {
                return true;
            }
            for (int callee : site.callees()) {
                /* An entry no return reached is "never returns"; a void method's that returns is unknown. */
                if (infos[callee].returnUnknown || infos[callee].returned != null) {
                    return true;
                }
            }
            return false;
        }
    }

    private record Analyzed<V>(List<Invoke> invokes, MethodResult<V> result, MethodEnvironment<V> environment) {
    }

    /* The call graph. */

    /**
     * Finds which methods are open, which methods each one calls and is called by, and the strongly
     * connected components of that call graph.
     */
    private void connect() {
        int n = infos.length;
        for (Info<V> info : infos) {
            info.openReason = program.openReason(info.method);
        }
        int[] callerCounts = new int[n];
        int[][] successors = new int[n][];
        for (Info<V> info : infos) {
            int[] callees = new int[0];
            int count = 0;
            for (CallSite site : info.callSites) {
                callSites++;
                for (int callee : site.callees()) {
                    Info<V> target = infos[callee];
                    if (site.arguments() != target.parameterCount && target.openReason == null) {
                        /* A call through a method that takes its arguments differently. */
                        target.openReason = "called with another number of arguments";
                    }
                    if (count == callees.length) {
                        callees = Arrays.copyOf(callees, Math.max(4, count * 2));
                    }
                    callees[count++] = callee;
                }
            }
            successors[info.index] = distinct(callees, count);
            info.callees = successors[info.index];
            for (int callee : successors[info.index]) {
                callerCounts[callee]++;
            }
        }
        int[][] callers = new int[n][];
        for (int i = 0; i < n; i++) {
            callers[i] = new int[callerCounts[i]];
            callerCounts[i] = 0;
        }
        for (int i = 0; i < n; i++) {
            for (int callee : successors[i]) {
                callers[callee][callerCounts[callee]++] = i;
            }
        }
        for (Info<V> info : infos) {
            info.callers = callers[info.index];
            if (info.openReason == null && info.callers.length == 0) {
                /* It runs, but no call site calls it: something else does. */
                info.openReason = "no call site in the graphs";
            }
            if (info.openReason != null) {
                openReasons.put(info.openReason, openReasons.get(info.openReason, 0) + 1);
            }
        }
        findComponents(successors);
        levels(successors, callers);
    }

    /** Tarjan's algorithm, without recursion. Components come out callees first. */
    private void findComponents(int[][] successors) {
        int n = infos.length;
        int[] order = new int[n];
        Arrays.fill(order, -1);
        int[] low = new int[n];
        boolean[] onStack = new boolean[n];
        int[] stack = new int[n];
        int stackSize = 0;
        int[] path = new int[n];
        int[] nextEdge = new int[n];
        int pathSize = 0;
        int counter = 0;
        List<int[]> found = new ArrayList<>();
        for (int root = 0; root < n; root++) {
            if (order[root] != -1) {
                continue;
            }
            order[root] = counter;
            low[root] = counter++;
            stack[stackSize++] = root;
            onStack[root] = true;
            path[pathSize] = root;
            nextEdge[pathSize++] = 0;
            while (pathSize > 0) {
                int v = path[pathSize - 1];
                if (nextEdge[pathSize - 1] < successors[v].length) {
                    int w = successors[v][nextEdge[pathSize - 1]++];
                    if (order[w] == -1) {
                        order[w] = counter;
                        low[w] = counter++;
                        stack[stackSize++] = w;
                        onStack[w] = true;
                        path[pathSize] = w;
                        nextEdge[pathSize++] = 0;
                    } else if (onStack[w]) {
                        low[v] = Math.min(low[v], order[w]);
                    }
                    continue;
                }
                pathSize--;
                if (pathSize > 0) {
                    int parent = path[pathSize - 1];
                    low[parent] = Math.min(low[parent], low[v]);
                }
                if (low[v] == order[v]) {
                    int size = 0;
                    while (stack[stackSize - 1 - size] != v) {
                        size++;
                    }
                    size++;
                    int[] component = Arrays.copyOfRange(stack, stackSize - size, stackSize);
                    stackSize -= size;
                    for (int member : component) {
                        onStack[member] = false;
                    }
                    Arrays.sort(component);
                    found.add(component);
                }
            }
        }
        components = found.toArray(new int[0][]);
        recursive = new boolean[components.length];
        for (int c = 0; c < components.length; c++) {
            for (int member : components[c]) {
                infos[member].component = c;
            }
            int first = components[c][0];
            recursive[c] = components[c].length > 1 || Arrays.binarySearch(successors[first], first) >= 0;
        }
    }

    /**
     * Groups the components by depth. In the return phase a component's depth is one more than that of
     * the deepest component it calls; in the parameter phase, one more than that of the deepest
     * component calling it. Components of one depth don't call each other.
     */
    private void levels(int[][] successors, int[][] callers) {
        int count = components.length;
        int[] depth = new int[count];
        for (int c = 0; c < count; c++) {
            /* Components come callees first, so the components called are done. */
            for (int member : components[c]) {
                for (int callee : successors[member]) {
                    int other = infos[callee].component;
                    if (other != c) {
                        depth[c] = Math.max(depth[c], depth[other] + 1);
                    }
                }
            }
        }
        returnLevels = group(depth);
        int[] height = new int[count];
        for (int c = count - 1; c >= 0; c--) {
            for (int member : components[c]) {
                for (int caller : callers[member]) {
                    int other = infos[caller].component;
                    if (other != c) {
                        height[c] = Math.max(height[c], height[other] + 1);
                    }
                }
            }
        }
        parameterLevels = group(height);
    }

    private static int[][] group(int[] levelOf) {
        int levels = 0;
        for (int level : levelOf) {
            levels = Math.max(levels, level + 1);
        }
        int[] sizes = new int[levels];
        for (int level : levelOf) {
            sizes[level]++;
        }
        int[][] grouped = new int[levels][];
        for (int level = 0; level < levels; level++) {
            grouped[level] = new int[sizes[level]];
            sizes[level] = 0;
        }
        for (int c = 0; c < levelOf.length; c++) {
            grouped[levelOf[c]][sizes[levelOf[c]]++] = c;
        }
        return grouped;
    }

    /* The phases. */

    private void forEachMethod(Consumer<Info<V>> action) {
        if (parallel) {
            Arrays.stream(infos).parallel().forEach(action);
        } else {
            for (Info<V> info : infos) {
                action.accept(info);
            }
        }
    }

    /** Runs {@code action} for 0 to {@code count - 1}, in parallel if the analysis is. */
    private void forEachIndex(int count, IntConsumer action) {
        if (parallel && count > 1) {
            IntStream.range(0, count).parallel().forEach(action);
        } else {
            for (int i = 0; i < count; i++) {
                action.accept(i);
            }
        }
    }

    /** Processes the components level by level; the components of one level in parallel. */
    private void forEachLevel(int[][] levels, IntConsumer component) {
        for (int[] level : levels) {
            forEachIndex(level.length, i -> component.accept(level[i]));
        }
    }

    private List<Info<V>> calledMembers(int[] component) {
        List<Info<V>> called = new ArrayList<>();
        for (int member : component) {
            if (infos[member].parameters != null) {
                called.add(infos[member]);
            }
        }
        return called;
    }

    private List<Info<V>> members(BitSet indices) {
        List<Info<V>> members = new ArrayList<>(indices.cardinality());
        for (int i = indices.nextSetBit(0); i >= 0; i = indices.nextSetBit(i + 1)) {
            members.add(infos[i]);
        }
        return members;
    }

    /* The return phase. */

    private void startReturnPhase() {
        for (Info<V> info : infos) {
            info.returned = null;
            info.returnUnknown = false;
            info.returnSame = false;
            info.changes = 0;
        }
    }

    private void endReturnPhase() {
        for (Info<V> info : infos) {
            info.lastReturn = returnEntry(info);
        }
    }

    private static <V> Object returnEntry(Info<V> info) {
        return info.returnUnknown ? UNKNOWN : info.returned;
    }

    private void returnComponent(int c) {
        int[] component = components[c];
        if (!reuseReturns(c)) {
            if (recursive[c]) {
                iterateReturns(c);
            } else {
                Info<V> info = infos[component[0]];
                if (info.parameters != null) {
                    applyReturn(info, returnOf(info), false);
                }
            }
            for (int member : component) {
                Info<V> info = infos[member];
                info.returnInputs = entry(info);
                info.returnAnalyzed = true;
            }
        }
        for (int member : component) {
            Info<V> info = infos[member];
            info.returnSame = Objects.equals(returnEntry(info), info.lastReturn);
        }
    }

    /**
     * Takes component {@code c}'s return entries from the last return phase, if its analyses would
     * be the same as then: every member had the same parameters then, and every method the members
     * call outside the component returned the same then as now. Returns whether it did.
     */
    @SuppressWarnings("unchecked")
    private boolean reuseReturns(int c) {
        if (!limits.reuse()) {
            return false;
        }
        int[] component = components[c];
        for (int member : component) {
            Info<V> info = infos[member];
            if (!info.returnAnalyzed || !Objects.equals(entry(info), info.returnInputs)) {
                return false;
            }
            for (int callee : info.callees) {
                if (infos[callee].component != c && !infos[callee].returnSame) {
                    return false;
                }
            }
        }
        for (int member : component) {
            Info<V> info = infos[member];
            info.returnUnknown = info.lastReturn == UNKNOWN;
            info.returned = info.returnUnknown ? null : (V) info.lastReturn;
        }
        return true;
    }

    /**
     * Analyzes the methods of a recursive component until their return entries stop growing, in
     * rounds: each round analyzes every called member whose callees' returns grew in the last
     * round, all against the entries as they were at the end of the last round, so they can run in
     * parallel and the result does not depend on the order.
     */
    private void iterateReturns(int c) {
        int[] component = components[c];
        List<Info<V>> round = calledMembers(component);
        long budget = (long) limits.roundsPerRecursiveMethod() * component.length;
        while (!round.isEmpty()) {
            budget -= round.size();
            if (budget < 0) {
                giveUpReturns(component);
                return;
            }
            List<Info<V>> current = round;
            Object[] values = new Object[current.size()];
            forEachIndex(values.length, i -> values[i] = returnOf(current.get(i)));
            BitSet next = new BitSet();
            for (int i = 0; i < values.length; i++) {
                Info<V> info = current.get(i);
                if (applyReturn(info, values[i], true)) {
                    for (int caller : info.callers) {
                        if (infos[caller].component == c && infos[caller].parameters != null) {
                            next.set(caller);
                        }
                    }
                }
            }
            round = members(next);
        }
    }

    /** What a method returns with the current tables: a value, {@link #NEVER} or {@link #UNKNOWN}. */
    private Object returnOf(Info<V> info) {
        if (info.failed) {
            return UNKNOWN;
        }
        return program.withGraph(info.method, graph -> {
            Analyzed<V> analyzed = analyze(info, graph);
            if (analyzed == null || !analyzed.result().isComplete()) {
                return UNKNOWN;
            }
            if (!analyzed.result().returns()) {
                return NEVER;
            }
            V value = analyzed.result().returnValue();
            /* Null if the method returns nothing: then no caller asks. */
            return value == null ? UNKNOWN : value;
        });
    }

    /** Puts {@code value} into the method's return entry; returns whether the entry changed. */
    @SuppressWarnings("unchecked")
    private boolean applyReturn(Info<V> info, Object value, boolean widen) {
        if (value == NEVER) {
            /* The entry stays as it is: an entry no return has reached yet means "never returns". */
            return false;
        }
        if (value == UNKNOWN) {
            if (info.returnUnknown) {
                return false;
            }
            info.returnUnknown = true;
            info.returned = null;
            return true;
        }
        return growReturn(info, (V) value, widen);
    }

    private boolean growReturn(Info<V> info, V value, boolean widen) {
        if (info.returnUnknown || lattice.isBottom(value)) {
            return false;
        }
        V current = info.returned;
        if (current == null) {
            info.returned = value;
            return true;
        }
        if (lattice.leq(value, current)) {
            return false;
        }
        if (widen && info.changes >= limits.wideningDelay()) {
            info.returned = lattice.widen(current, value, methodLimits.thresholdsFor(info.changes - limits.wideningDelay() + 1, info.thresholds));
        } else {
            info.returned = lattice.join(current, value);
        }
        info.changes++;
        return true;
    }

    private void giveUpReturns(int[] component) {
        for (int member : component) {
            applyReturn(infos[member], UNKNOWN, false);
        }
    }

    /* The parameter phase. */

    private void startParameterPhase() {
        for (Info<V> info : infos) {
            info.parameters = info.openReason != null ? unknownParameters(info) : null;
            info.fields = Map.of();
            info.queued = null;
            info.changes = 0;
        }
    }

    private void parameterComponent(int c) {
        int[] component = components[c];
        for (int member : component) {
            receiveArguments(infos[member]);
        }
        if (reuseParameters(c)) {
            return;
        }
        List<ParameterEntry<V>> before = new ArrayList<>(component.length);
        for (int member : component) {
            before.add(entry(infos[member]));
            infos[member].passed = null;
        }
        if (recursive[c]) {
            iterateParameters(c);
        } else {
            Info<V> info = infos[component[0]];
            if (info.parameters != null) {
                analyzeForParameters(info, null);
            }
        }
        for (int i = 0; i < component.length; i++) {
            Info<V> info = infos[component[i]];
            info.parameterInputs = before.get(i);
            info.parameterResult = entry(info);
            info.parameterAnalyzed = true;
        }
    }

    /**
     * Takes component {@code c}'s parameter entries, and the arguments it passed to other
     * components, from the last parameter phase, if its analyses would be the same as then: its
     * members arrived with the same parameters then, and every method they call returned the same
     * in the return phase before then as in the one before now. Returns whether it did.
     */
    private boolean reuseParameters(int c) {
        if (!limits.reuse()) {
            return false;
        }
        int[] component = components[c];
        for (int member : component) {
            Info<V> info = infos[member];
            if (!info.parameterAnalyzed || !Objects.equals(entry(info), info.parameterInputs)) {
                return false;
            }
            for (int callee : info.callees) {
                if (!infos[callee].returnSame) {
                    return false;
                }
            }
        }
        for (int member : component) {
            Info<V> info = infos[member];
            info.parameters = info.parameterResult == null ? null : info.parameterResult.values();
            info.fields = info.parameterResult == null ? Map.of() : info.parameterResult.fields();
            if (info.passed != null) {
                for (int site = 0; site < info.passed.length; site++) {
                    if (info.passed[site] != null) {
                        for (Arguments<V> arguments : info.passed[site]) {
                            for (int callee : info.callSites[site].callees()) {
                                Info<V> target = infos[callee];
                                if (target.component != c && target.openReason == null) {
                                    queue(target, arguments);
                                }
                            }
                        }
                    }
                }
            }
        }
        return true;
    }

    /**
     * Arguments one call passed, and the facts on their fields keyed by the callee's parameters, kept
     * until the callee's component is analyzed.
     */
    private record Arguments<V>(int caller, int site, List<V> values, Map<FieldFacts.Key, FieldFacts.Fact<V>> fields) {
    }

    /** A parameter table entry: the values, and the facts on the parameters' fields. */
    private record ParameterEntry<V>(List<V> values, Map<FieldFacts.Key, FieldFacts.Fact<V>> fields) {
        @Override
        public String toString() {
            return fields.isEmpty() ? values.toString() : values + " " + fields;
        }
    }

    /** The method's parameter table entry, null if it is never called. */
    private static <V> ParameterEntry<V> entry(Info<V> info) {
        return info.parameters == null ? null : new ParameterEntry<>(info.parameters, info.fields);
    }

    /** By caller, then call site; the sort is stable, so one call's arguments keep their order. */
    private static final Comparator<Arguments<?>> ARGUMENT_ORDER = Comparator.<Arguments<?>> comparingInt(Arguments::caller).thenComparingInt(Arguments::site);

    private static <V> void queue(Info<V> target, Arguments<V> arguments) {
        /* Components of the same depth may pass arguments to it at the same time. */
        synchronized (target) {
            if (target.queued == null) {
                target.queued = new ArrayList<>();
            }
            target.queued.add(arguments);
        }
    }

    /** Joins the arguments other components passed to {@code info} into its parameters, in order. */
    private void receiveArguments(Info<V> info) {
        List<Arguments<V>> queued = info.queued;
        if (queued == null) {
            return;
        }
        info.queued = null;
        queued.sort(ARGUMENT_ORDER);
        for (Arguments<V> arguments : queued) {
            growParameters(info, arguments.values(), arguments.fields(), false);
        }
    }

    /**
     * Analyzes the methods of a recursive component until their parameter entries stop growing, in
     * rounds like {@link #iterateReturns}: what a round passes to the component's own methods is
     * joined per callee and applied after the round, in a fixed order.
     */
    private void iterateParameters(int c) {
        int[] component = components[c];
        List<Info<V>> round = calledMembers(component);
        long budget = (long) limits.roundsPerRecursiveMethod() * component.length;
        while (!round.isEmpty()) {
            budget -= round.size();
            if (budget < 0) {
                giveUpParameters(component);
                return;
            }
            List<Info<V>> current = round;
            EconomicMap<Info<V>, List<Arguments<V>>> inside = EconomicMap.create(Equivalence.IDENTITY);
            forEachIndex(current.size(), i -> analyzeForParameters(current.get(i), inside));
            List<Info<V>> targets = new ArrayList<>();
            for (Info<V> target : inside.getKeys()) {
                targets.add(target);
            }
            targets.sort(Comparator.comparingInt(target -> target.index));
            BitSet next = new BitSet();
            for (Info<V> target : targets) {
                List<Arguments<V>> received = inside.get(target);
                received.sort(ARGUMENT_ORDER);
                List<V> joined = null;
                Map<FieldFacts.Key, FieldFacts.Fact<V>> joinedFields = null;
                for (Arguments<V> arguments : received) {
                    joined = joinArguments(joined, arguments.values());
                    joinedFields = joinedFields == null ? arguments.fields() : FieldFacts.join(lattice, joinedFields, arguments.fields());
                }
                if (growParameters(target, joined, joinedFields, true)) {
                    next.set(target.index);
                }
            }
            round = members(next);
        }
    }

    /**
     * Analyzes a method and passes the arguments of the calls it makes on: at once to callees in
     * other components, and through {@code inside}, joined per callee, to callees in its own.
     */
    private void analyzeForParameters(Info<V> info, EconomicMap<Info<V>, List<Arguments<V>>> inside) {
        if (info.failed) {
            for (int site = 0; site < info.callSites.length; site++) {
                pass(info, site, null, Map.of(), inside);
            }
            return;
        }
        program.withGraph(info.method, graph -> {
            Analyzed<V> analyzed = analyze(info, graph);
            MethodResult<V> result = analyzed == null ? null : analyzed.result();
            List<Invoke> invokes = analyzed == null ? invokes(graph) : analyzed.invokes();
            for (int site = 0; site < invokes.size(); site++) {
                if (info.callSites[site].callees().length == 0) {
                    continue;
                }
                List<V> arguments;
                Map<FieldFacts.Key, FieldFacts.Fact<V>> fields = Map.of();
                if (result != null && result.isComplete()) {
                    arguments = result.arguments(invokes.get(site));
                    fields = result.argumentFields(invokes.get(site));
                    if (arguments == null) {
                        /* The call never runs. */
                        continue;
                    }
                } else {
                    /* Nothing known from the analysis: the arguments' own stamps still hold. */
                    arguments = tops(invokes.get(site));
                }
                pass(info, site, arguments, fields, inside);
            }
            return null;
        });
    }

    /**
     * Passes the arguments of one call (null if unknown) to its callees, and records what went to
     * other components, for {@link #reuseParameters}.
     */
    @SuppressWarnings("unchecked")
    private void pass(Info<V> caller, int site, List<V> arguments, Map<FieldFacts.Key, FieldFacts.Fact<V>> fields, EconomicMap<Info<V>, List<Arguments<V>>> inside) {
        CallSite callSite = caller.callSites[site];
        List<V> given = arguments != null ? arguments : Collections.nCopies(callSite.arguments(), null);
        Arguments<V> passed = new Arguments<>(caller.index, site, given, arguments != null ? fields : Map.of());
        boolean toOthers = false;
        for (int callee : callSite.callees()) {
            Info<V> target = infos[callee];
            if (target.openReason != null) {
                continue;
            }
            if (target.component != caller.component) {
                toOthers = true;
                queue(target, passed);
            } else if (inside != null) {
                synchronized (inside) {
                    List<Arguments<V>> received = inside.get(target);
                    if (received == null) {
                        received = new ArrayList<>();
                        inside.put(target, received);
                    }
                    received.add(passed);
                }
            } else {
                /* Giving up on the component: its methods' parameters are already unknown. */
                growParameters(target, given, passed.fields(), false);
            }
        }
        if (toOthers) {
            if (caller.passed == null) {
                caller.passed = (List<Arguments<V>>[]) new List<?>[caller.callSites.length];
            }
            if (caller.passed[site] == null) {
                caller.passed[site] = new ArrayList<>();
            }
            caller.passed[site].add(passed);
        }
    }

    /** Joins two argument lists element by element; an unknown (null) element stays unknown. */
    private List<V> joinArguments(List<V> a, List<V> b) {
        if (a == null) {
            return b;
        }
        List<V> joined = new ArrayList<>(a.size());
        for (int i = 0; i < a.size(); i++) {
            V x = a.get(i);
            V y = b.get(i);
            joined.add(x == null || y == null ? null : lattice.join(x, y));
        }
        return joined;
    }

    private List<V> tops(Invoke invoke) {
        List<V> values = new ArrayList<>();
        if (invoke.callTarget() != null) {
            for (ValueNode argument : invoke.callTarget().arguments()) {
                values.add(semantics.top(argument));
            }
        }
        return values;
    }

    /**
     * Joins {@code arguments} into {@code target}'s parameters; null elements are unknown. Returns
     * whether they grew.
     */
    private boolean growParameters(Info<V> target, List<V> arguments, Map<FieldFacts.Key, FieldFacts.Fact<V>> fields, boolean widen) {
        if (target.openReason != null) {
            return false;
        }
        List<V> current = target.parameters;
        if (current == null) {
            target.parameters = Collections.unmodifiableList(new ArrayList<>(arguments));
            target.fields = fields;
            return true;
        }
        Map<FieldFacts.Key, FieldFacts.Fact<V>> nextFields = target.fields;
        if (!FieldFacts.leq(lattice, fields, target.fields)) {
            if (widen && target.changes >= limits.wideningDelay()) {
                nextFields = FieldFacts.widen(lattice, target.fields, fields, methodLimits.thresholdsFor(target.changes - limits.wideningDelay() + 1, target.thresholds));
            } else {
                nextFields = FieldFacts.join(lattice, target.fields, fields);
            }
        }
        boolean fieldsGrew = !nextFields.equals(target.fields);
        target.fields = nextFields;
        List<V> next = null;
        for (int i = 0; i < current.size(); i++) {
            V before = current.get(i);
            if (before == null) {
                continue;
            }
            V argument = arguments.get(i);
            if (argument != null && lattice.leq(argument, before)) {
                continue;
            }
            V after;
            if (argument == null) {
                after = null;
            } else if (widen && target.changes >= limits.wideningDelay()) {
                after = lattice.widen(before, argument, methodLimits.thresholdsFor(target.changes - limits.wideningDelay() + 1, target.thresholds));
            } else {
                after = lattice.join(before, argument);
            }
            if (next == null) {
                next = new ArrayList<>(current);
            }
            next.set(i, after);
        }
        if (next == null && !fieldsGrew) {
            return false;
        }
        if (next != null) {
            target.parameters = Collections.unmodifiableList(next);
        }
        if (widen) {
            /* Only growth inside recursion counts: calls from outside all come before it. */
            target.changes++;
        }
        return true;
    }

    private void giveUpParameters(int[] component) {
        for (int member : component) {
            Info<V> info = infos[member];
            if (info.openReason == null) {
                info.parameters = unknownParameters(info);
                info.fields = Map.of();
            }
        }
        for (int member : component) {
            Info<V> info = infos[member];
            for (int site = 0; site < info.callSites.length; site++) {
                pass(info, site, null, Map.of(), null);
            }
        }
    }

    private static <V> List<V> unknownParameters(Info<V> info) {
        return Collections.nCopies(info.parameterCount, null);
    }

    private void analyzeFinal(Info<V> info) {
        if (info.parameters == null) {
            listener.neverCalled(info.method);
            return;
        }
        if (info.failed) {
            return;
        }
        program.withGraph(info.method, graph -> {
            Analyzed<V> analyzed = analyze(info, graph);
            if (analyzed != null) {
                listener.acrossMethods(info.method, graph, analyzed.result(), analyzed.environment());
            }
            return null;
        });
    }

    /* Comparing a table with its value in the previous phase. */

    private static final Object UNKNOWN = new Object() {
        @Override
        public String toString() {
            return "unknown";
        }
    };

    /** What {@link #returnOf} gives for a method that never returns normally. */
    private static final Object NEVER = new Object() {
        @Override
        public String toString() {
            return "never returns";
        }
    };

    private Object[] returnSnapshot() {
        Object[] snapshot = new Object[infos.length];
        for (Info<V> info : infos) {
            snapshot[info.index] = info.returnUnknown ? UNKNOWN : info.returned;
        }
        return snapshot;
    }

    /** Sets in {@code changed} the entries that differ between two snapshots of a table, all of them if there was none before. */
    private void differences(Object[] before, Object[] now, List<String> examples, BitSet changed) {
        if (before == null) {
            changed.set(0, now.length);
            return;
        }
        for (int i = 0; i < now.length; i++) {
            if (!Objects.equals(before[i], now[i])) {
                changed.set(i);
                if (examples.size() < 3) {
                    examples.add(infos[i].method.format("%H.%n(%p)") + ": " + before[i] + " -> " + now[i]);
                }
            }
        }
    }

    private Object[] parameterSnapshot() {
        Object[] snapshot = new Object[infos.length];
        for (Info<V> info : infos) {
            snapshot[info.index] = entry(info);
        }
        return snapshot;
    }

    private static int[] distinct(int[] values, int count) {
        if (count == 0) {
            return NO_METHODS;
        }
        int[] sorted = Arrays.copyOf(values, count);
        Arrays.sort(sorted);
        int size = 1;
        for (int i = 1; i < sorted.length; i++) {
            if (sorted[i] != sorted[size - 1]) {
                sorted[size++] = sorted[i];
            }
        }
        return size == sorted.length ? sorted : Arrays.copyOf(sorted, size);
    }

    /**
     * A call site: the method its graph names, the callees it can reach, whether some callee is
     * unknown or has no graph (then its result is unknown), and how many arguments it passes.
     */
    private record CallSite(ResolvedJavaMethod target, int[] callees, boolean unknown, int arguments) {
    }

    /** Everything kept about one method. */
    private static final class Info<V> {
        final int index;
        final ResolvedJavaMethod method;
        /** Including the receiver. */
        final int parameterCount;
        CallSite[] callSites = new CallSite[0];
        int[] callers = NO_METHODS;
        WideningThresholds thresholds = WideningThresholds.NONE;
        String openReason;
        int component;
        boolean failed;
        /** The distinct methods its call sites can call. */
        int[] callees = NO_METHODS;
        /** This method's parameter table entry: null if never called, an element null if unknown. */
        List<V> parameters;
        /** The facts on the parameters' fields every call passed; meaningless while {@link #parameters} is null. */
        Map<FieldFacts.Key, FieldFacts.Fact<V>> fields = Map.of();
        /**
         * This method's return table entry: null if it never returns, or hasn't yet in this phase;
         * meaningless if {@link #returnUnknown}.
         */
        V returned;
        boolean returnUnknown;
        /** How many times this phase's entry grew, for widening. */
        int changes;

        /*
         * What the last phase of each kind took and gave, for reuse (Limits#reuse): the parameters
         * of the last return analysis and the return entry at the end of that phase; the parameters
         * before and after the last parameter analysis of the component, and per call site the
         * arguments passed to other components then, in order (null where nothing).
         */
        boolean returnAnalyzed;
        ParameterEntry<V> returnInputs;
        Object lastReturn;
        /** In this return phase: whether the entry came out as {@link #lastReturn}. */
        boolean returnSame;
        boolean parameterAnalyzed;
        ParameterEntry<V> parameterInputs;
        ParameterEntry<V> parameterResult;
        List<Arguments<V>>[] passed;
        /** Arguments other components passed in this parameter phase, until its component is analyzed. */
        List<Arguments<V>> queued;

        Info(int index, ResolvedJavaMethod method) {
            this.index = index;
            this.method = method;
            this.parameterCount = method.getSignature().getParameterCount(!method.isStatic());
        }
    }
}
