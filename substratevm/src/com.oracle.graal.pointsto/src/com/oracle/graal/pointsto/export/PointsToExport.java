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
package com.oracle.graal.pointsto.export;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.Consumer;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.AbstractAnalysisEngine;
import com.oracle.graal.pointsto.PointsToAnalysis;
import com.oracle.graal.pointsto.flow.AnalysisParsedGraph;
import com.oracle.graal.pointsto.flow.InvokeTypeFlow;
import com.oracle.graal.pointsto.flow.MethodFlowsGraph;
import com.oracle.graal.pointsto.flow.MethodTypeFlowBuilder;
import com.oracle.graal.pointsto.flow.StoreFieldTypeFlow;
import com.oracle.graal.pointsto.flow.TypeFlow;
import com.oracle.graal.pointsto.meta.AnalysisField;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.graal.pointsto.meta.AnalysisUniverse;
import com.oracle.graal.pointsto.meta.PointsToAnalysisMethod;
import com.oracle.graal.pointsto.phases.InlineBeforeAnalysis;

import jdk.graal.compiler.debug.DebugContext;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.CallTargetNode;
import jdk.graal.compiler.nodes.FieldLocationIdentity;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.NamedLocationIdentity;
import jdk.graal.compiler.nodes.ParameterNode;
import jdk.graal.compiler.nodes.ReturnNode;
import jdk.graal.compiler.nodes.StartNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.extended.BytecodeExceptionNode;
import jdk.graal.compiler.nodes.extended.ForeignCall;
import jdk.graal.compiler.nodes.extended.MonitorEnter;
import jdk.graal.compiler.nodes.extended.MonitorExit;
import jdk.graal.compiler.nodes.java.AbstractNewObjectNode;
import jdk.graal.compiler.nodes.java.AccessFieldNode;
import jdk.graal.compiler.nodes.java.AccessIndexedNode;
import jdk.graal.compiler.nodes.java.AccessMonitorNode;
import jdk.graal.compiler.nodes.java.ArrayLengthNode;
import jdk.graal.compiler.nodes.java.ExceptionObjectNode;
import jdk.graal.compiler.nodes.java.FinalFieldBarrierNode;
import jdk.graal.compiler.nodes.java.LoadFieldNode;
import jdk.graal.compiler.nodes.java.LoadIndexedNode;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.graal.compiler.nodes.memory.MemoryAccess;
import jdk.graal.compiler.nodes.memory.MemoryKill;
import jdk.graal.compiler.nodes.memory.OrderedMemoryAccess;
import jdk.graal.compiler.nodes.util.GraphUtil;
import jdk.graal.compiler.nodes.virtual.CommitAllocationNode;
import jdk.graal.compiler.replacements.nodes.BasicArrayCopyNode;
import jdk.graal.compiler.replacements.nodes.ObjectClone;
import jdk.vm.ci.code.BytecodePosition;
import jdk.vm.ci.meta.JavaKind;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.ResolvedJavaMethod;

/**
 * Collects what a finished points-to analysis knows about each reachable method's effects, and
 * works out from it what a call to each method may write ({@link KillSetComputation}).
 * <p>
 * For every method it records its <em>facts</em>: the fields and array kinds it writes, whether it
 * allocates, the targets of its calls, and whether something in it forces a call to it to kill
 * everything: an acquire or a release (a lock, a volatile access, a fence, an atomic update), a
 * call the analysis found no target for, or a memory effect that has no name. They come from the
 * graph the analysis built the method's type flows from, recorded while the analysis ran
 * ({@link #recordDuringAnalysis}), and from the method's final type flows. A method without a
 * recording has its graph decoded again after the analysis.
 * <p>
 * The facts and the kill sets are keyed by the analysis' own objects: methods by
 * {@link AnalysisMethod}, locations by {@link AnalysisField}, {@link JavaKind} for array elements
 * and {@link LocationIdentity} for anything else. Names are made only to write {@code kills.txt}
 * ({@link KillSetTable#lines}) and for the options that name methods ({@link #nameMethods}).
 */
public final class PointsToExport {

    private PointsToExport() {
    }

    /** Time per step in nanoseconds (facts, recording, kill sets) for the last run of {@link #killSets}. */
    public static final Map<String, Long> STEP_NANOS = new ConcurrentHashMap<>();

    /** Per method, what its graph contained when the analysis built its flows; null when not recording. */
    private static volatile Map<AnalysisMethod, Recorded> recorded;

    /** Time spent recording, summed over the analysis threads. */
    private static final AtomicLong RECORDING_NANOS = new AtomicLong();

    /** Fields in the graphs that are no field of the analysis and could not be looked up; their methods kill everything. */
    private static final AtomicInteger UNKNOWN_FIELDS = new AtomicInteger();

    /** Measurement only: whether each method keeps why it blocks ({@link Facts#blockers}), for blockers.txt. */
    private static volatile boolean diagnose;

    /**
     * Measurement only: whether every method keeps why it blocks, for
     * {@link KillSetTable#blockerLines}. Changes no kill set. Call before {@link #recordDuringAnalysis}.
     */
    public static void diagnoseBlockers(boolean on) {
        diagnose = on;
    }

    /** Measurement only, never sound: name prefixes of the methods taken as harmless leaves; empty for real kill sets. */
    private static volatile List<String> harmless = List.of();

    /** How many methods the last {@link #killSets} took as harmless leaves. */
    static volatile int harmlessLeaves;

    /** The exception model's rules, or null when it is off ({@link #exceptionModel}). */
    private static volatile ExceptionModel exceptionModel;

    /**
     * Turns the exception model on (null: off). Each method then also gets the facts about its
     * receiver: whether it may escape, which calls are on it, and which of its blockers are locks
     * of it. With them, {@link KillSetComputation} adds a second kill set for the methods that keep
     * their receiver unpublished ({@link UnpublishedCopies}). Call before
     * {@link #recordDuringAnalysis}.
     */
    public static void exceptionModel(ExceptionModel model) {
        exceptionModel = model;
    }

    /** Whether each method keeps why it blocks: for blockers.txt, and for the exception model's check. */
    private static boolean keepWhy() {
        return diagnose || exceptionModel != null;
    }

    /**
     * Measurement only, never sound: the methods whose names (as in kills.txt) start with one of
     * {@code prefixes} call nothing and block nothing in the kill sets; they keep their own writes.
     * Shows what a precise model of them could free; an image built so must not be run. Empty for
     * real kill sets. Call before {@link #killSets}.
     */
    public static void whatIfHarmless(List<String> prefixes) {
        harmless = List.copyOf(prefixes);
    }

    /** How many methods the last {@link #killSets} took as harmless leaves ({@link #whatIfHarmless}). */
    public static int harmlessLeaves() {
        return harmlessLeaves;
    }

    /**
     * Starts recording each method's graph while the analysis builds its type flows, so that the kill
     * sets can later be computed without decoding every graph a second time (most of the cost of
     * collecting the facts). If the analysis rebuilds a graph, the newer one replaces the older; a
     * method with no recording is decoded again. Call before the analysis starts.
     */
    public static void recordDuringAnalysis(PointsToAnalysis bb) {
        Map<AnalysisMethod, Recorded> graphs = new ConcurrentHashMap<>();
        RECORDING_NANOS.set(0);
        recorded = graphs;
        bb.setGraphListener((method, graph) -> {
            long start = System.nanoTime();
            Recorded found = new Recorded();
            try {
                ValueNode self = receiver(method, graph);
                for (Node n : graph.getNodes()) {
                    scan(n, method.isConstructor(), self, found);
                }
                receiverFacts(method, self, found);
                graphs.put(method, found);
            } catch (RuntimeException e) {
                // Don't let a scan failure break the analysis: this graph is decoded again after it, and the problem shows there.
                graphs.remove(method);
            }
            RECORDING_NANOS.addAndGet(System.nanoTime() - start);
        });
    }

    /** Stops recording and drops what was recorded. */
    public static void stopRecording(PointsToAnalysis bb) {
        bb.setGraphListener(null);
        recorded = null;
    }

    /** Package prefixes that are not part of the program by default: the JDK, Native Image and Graal. */
    private static final String[] PLATFORM = {
                    "java.", "javax.", "jdk.", "sun.", "com.sun.",
                    "com.oracle.", "org.graalvm.",
                    "org.ietf.", "org.jcp.", "org.w3c.", "org.xml.",
    };

    /**
     * Whether a class belongs to the program. {@code prefixes} is a comma-separated list of class-name
     * prefixes; empty means every class outside the platform packages, and {@code *} means every
     * class.
     */
    public static boolean isProgramClass(String className, String prefixes) {
        if (prefixes.equals("*")) {
            return true;
        }
        boolean named = false;
        for (String prefix : prefixes.split(",")) {
            if (!prefix.isEmpty()) {
                named = true;
                if (className.startsWith(prefix)) {
                    return true;
                }
            }
        }
        if (named) {
            return false;
        }
        for (String prefix : PLATFORM) {
            if (className.startsWith(prefix)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Collects the facts of every reachable method and works out what a call to each may write. The
     * facts come from the graphs recorded during the analysis when {@link #recordDuringAnalysis} was
     * called, and from graphs decoded again otherwise. Works on a finished analysis.
     * <p>
     * {@code compiled}: the graphs will be compiled into an image, so a call the analysis found no
     * target for can never execute.
     */
    public static KillSetTable killSets(PointsToAnalysis bb, AnalysisUniverse universe, boolean compiled) {
        STEP_NANOS.clear();
        UNKNOWN_FIELDS.set(0);
        StableNames.forget();
        long start = System.nanoTime();
        Map<AnalysisMethod, Recorded> recordedGraphs = recorded;
        List<Facts> facts = universe.getMethods().parallelStream()
                        .filter(method -> method.isReachable() && method instanceof PointsToAnalysisMethod ptm && ptm.getTypeFlow().flowsGraphCreated())
                        .map(method -> (PointsToAnalysisMethod) method)
                        .map(method -> recordedGraphs != null && recordedGraphs.get(method) instanceof Recorded graph ? recalled(universe, method, graph, compiled)
                                        : collect(bb, universe, method, compiled))
                        .toList();
        if (recordedGraphs != null) {
            STEP_NANOS.put("recording (summed over the analysis' threads)", RECORDING_NANOS.get());
            start = step("recorded facts", start);
        } else {
            start = step("facts", start);
        }
        KillSetTable table = KillSetComputation.compute(facts, diagnose, harmless, exceptionModel);
        step("kill sets", start);
        return table;
    }

    /** Fields in the graphs that could not be looked up in the analysis during the last {@link #killSets}; their methods kill everything. */
    public static int unknownFields() {
        return UNKNOWN_FIELDS.get();
    }

    /**
     * Names every hidden class, so that {@link #methodKey} names methods as {@code kills.txt} does.
     * Call before naming methods.
     */
    public static void nameMethods(AnalysisUniverse universe) {
        StableNames.nameHiddenClasses(universe.getTypes());
    }

    /** Adds the time since {@code start} to the named step and returns the current time. */
    private static long step(String name, long start) {
        long now = System.nanoTime();
        STEP_NANOS.merge(name, now - start, Long::sum);
        return now;
    }

    /** The facts of one method, replayed from the graph recorded during the analysis. */
    private static Facts recalled(AnalysisUniverse universe, PointsToAnalysisMethod ptm, Recorded graph, boolean compiled) {
        Facts f = new Facts(ptm);
        f.analysed = true;
        graph.replay(new Named(f, universe, flows(universe, ptm), compiled));
        flowFacts(universe, ptm, f);
        return f;
    }

    /**
     * The facts of one method from its graph decoded again after the analysis. A graph that fails to
     * decode (a plugin that only works before Native Image seals its registries) leaves the method
     * with an unknown effect: without a graph it may touch anything.
     */
    private static Facts collect(PointsToAnalysis bb, AnalysisUniverse universe, PointsToAnalysisMethod ptm, boolean compiled) {
        Facts f = new Facts(ptm);
        StructuredGraph body;
        try {
            body = analysisGraph(bb, ptm);
        } catch (VirtualMachineError e) {
            throw e;
        } catch (Throwable t) {
            f.block(keepWhy() ? "no-graph" : null);
            body = null;
        }
        if (body != null) {
            f.analysed = true;
            Named found = new Named(f, universe, flows(universe, ptm), compiled);
            ValueNode self = receiver(ptm, body);
            for (Node n : body.getNodes()) {
                scan(n, ptm.isConstructor(), self, found);
            }
            receiverFacts(ptm, self, found);
        }
        flowFacts(universe, ptm, f);
        return f;
    }

    /**
     * The graph the analysis built the method's flows from, null for a method without a body.
     */
    @SuppressWarnings("try")
    private static StructuredGraph analysisGraph(PointsToAnalysis bb, PointsToAnalysisMethod method) {
        AnalysisParsedGraph parsed = method.ensureGraphParsed(bb);
        if (parsed.getEncodedGraph() == null) {
            return null;
        }
        StructuredGraph graph = InlineBeforeAnalysis.decodeGraph(bb, method, parsed);
        try (DebugContext.Scope s = graph.getDebug().scope("PointsToExport", graph)) {
            MethodTypeFlowBuilder.optimizeGraphBeforeAnalysis(bb, method, graph);
        } catch (Throwable e) {
            throw graph.getDebug().handle(e);
        }
        return graph;
    }

    /**
     * Adds what a method's type flows show beyond its graph: the fields stored, and the resolved call
     * targets (every target the analysis considers possible for a virtual call).
     */
    private static void flowFacts(AnalysisUniverse universe, PointsToAnalysisMethod ptm, Facts f) {
        MethodFlowsGraph graph = ptm.getTypeFlow().getMethodFlowsGraph();
        for (TypeFlow<?> flow : graph.flows()) {
            if (flow instanceof StoreFieldTypeFlow store) {
                f.writes.add(store.field());
            }
        }
        for (InvokeTypeFlow invoke : graph.getInvokes()) {
            f.callees.addAll(invoke.getOriginalCallees());
            if (f.thisKeys != null) {
                // Exception model: an invoke whose position only calls on the receiver has callees
                // on it; any other (also a position shared with another call, or one no call of the
                // graph matched) has callees on other objects. A callee may be in both.
                FlowKey key = new FlowKey(invoke.getBci(), analysisMethod(universe, invoke.getTargetMethod()));
                if (f.thisKeys.contains(key)) {
                    f.thisCallees.addAll(invoke.getOriginalCallees());
                }
                if (!f.thisKeys.contains(key) || f.otherKeys.contains(key)) {
                    f.otherCallees.addAll(invoke.getOriginalCallees());
                }
            }
        }
    }

    /** Where the analysis keeps an invoke's flows: its outermost call site and its target. */
    private record FlowKey(int bci, ResolvedJavaMethod target) {
    }

    /**
     * A method's invoke flows by the position the analysis gives them: for an invoke inlined
     * before it, the outermost call site, which more than one invoke may share.
     */
    private static Map<FlowKey, List<InvokeTypeFlow>> flows(AnalysisUniverse universe, PointsToAnalysisMethod method) {
        Map<FlowKey, List<InvokeTypeFlow>> flows = new HashMap<>();
        for (InvokeTypeFlow flow : method.getTypeFlow().getMethodFlowsGraph().getInvokes()) {
            flows.computeIfAbsent(new FlowKey(flow.getBci(), analysisMethod(universe, flow.getTargetMethod())), k -> new ArrayList<>()).add(flow);
        }
        return flows;
    }

    /** The analysis' method for a call target, so that a graph's target and a flow's target compare equal; null stays null (an indirect call). */
    private static ResolvedJavaMethod analysisMethod(AnalysisUniverse universe, ResolvedJavaMethod method) {
        if (method == null || method instanceof AnalysisMethod) {
            return method;
        }
        try {
            AnalysisMethod found = universe.lookup(method);
            return found != null ? found : method;
        } catch (RuntimeException e) {
            return method;
        }
    }

    /** The analysis' field for a field in a graph, or null if it has none. */
    private static AnalysisField analysisField(AnalysisUniverse universe, ResolvedJavaField field) {
        if (field instanceof AnalysisField analysisField) {
            return analysisField;
        }
        try {
            return universe.lookup(field);
        } catch (RuntimeException e) {
            return null;
        }
    }

    /** Where the analysis puts an invoke's flows: the outermost call site, see {@link #flows}. */
    private static int flowBci(Invoke invoke) {
        BytecodePosition position = invoke.asFixedNode().getNodeSourcePosition();
        while (position != null && position.getCaller() != null) {
            position = position.getCaller();
        }
        return position != null ? position.getBCI()
                        : AbstractAnalysisEngine.syntheticSourcePosition(invoke.asFixedNode(), invoke.asFixedNode().graph().method()).getBCI();
    }

    /**
     * Reports what one node does to memory: field and array writes, allocation, calls,
     * synchronization, and the locations any other memory node kills (as Graal declares them). The
     * node is not looked up here; {@code found} does that, now or after the analysis.
     */
    private static void scan(Node n, boolean constructor, ValueNode self, Scanned found) {
        if (n instanceof AccessFieldNode access) {
            found.field(access.field(), access instanceof LoadFieldNode, access.ordersMemoryAccesses());
        } else if (n instanceof AccessIndexedNode access) {
            found.elements(access.elementKind(), access instanceof LoadIndexedNode);
        } else if (n instanceof BasicArrayCopyNode copy && copy.getElementKind() != null) {
            found.elements(copy.getElementKind(), false);
        } else if (n instanceof BasicArrayCopyNode) {
            // Graal can't tell the element kind, so it says the copy kills anything. But System.arraycopy
            // only writes array elements, never a field: record a write of every kind.
            for (JavaKind kind : List.of(JavaKind.Byte, JavaKind.Char, JavaKind.Short, JavaKind.Int, JavaKind.Long, JavaKind.Float, JavaKind.Double, JavaKind.Object)) {
                found.elements(kind, false);
            }
        } else if (n instanceof AbstractNewObjectNode || n instanceof CommitAllocationNode) {
            found.allocates();
        } else if (n instanceof ObjectClone) {
            // Graal says a clone kills anything. It writes only the new object, which no caller can have
            // read.
            found.allocates();
        } else if (n instanceof Invoke invoke) {
            found.call(flowBci(invoke), invoke.getTargetMethod(), self != null && invoke.callTarget() instanceof MethodCallTargetNode target && target.invokeKind().hasReceiver() &&
                            !target.arguments().isEmpty() && GraphUtil.unproxify(target.arguments().get(0)) == self);
        } else if (n instanceof FinalFieldBarrierNode && constructor) {
            // A constructor's final-field barrier orders the stores before its object is published;
            // a call's kill set doesn't need it.
        } else if (self != null && n instanceof AccessMonitorNode monitor && GraphUtil.unproxify(monitor.object()) == self) {
            // Exception model: a lock of the receiver, which is no acquire or release while no
            // other thread can see the receiver.
            found.synchronizesOnThis(blockerKind(n));
        } else if ((MemoryKill.isMemoryKill(n) || n instanceof MemoryAccess) && !isBookkeeping(n)) {
            effects(n, found);
        }
    }

    /** Exception model: the receiver of a method's graph, or null (the model is off, a static method, or an unused receiver). */
    private static ValueNode receiver(AnalysisMethod method, StructuredGraph graph) {
        if (exceptionModel == null || method.isStatic()) {
            return null;
        }
        ParameterNode receiver = graph.getParameter(0);
        return receiver != null && receiver.isAlive() ? receiver : null;
    }

    /**
     * Exception model: reports each use that may let the receiver escape the method
     * ({@link ObjectUses}). Returning it is allowed, a call on it too: the caller follows what the
     * call returns, and the callee is checked with its own facts.
     */
    private static void receiverFacts(AnalysisMethod method, ValueNode self, Scanned found) {
        if (self == null) {
            return;
        }
        Set<String> kinds = new TreeSet<>();
        ObjectUses.walk(self, type -> ObjectUses.mayBeReceiver(method.getDeclaringClass(), type), new ObjectUses.Visitor() {
            @Override
            public boolean callOn(MethodCallTargetNode target) {
                return true;
            }

            @Override
            public void escape(Node use, ValueNode alias) {
                if (!(use instanceof ReturnNode)) {
                    kinds.add(escapeKind(use));
                }
            }
        });
        kinds.forEach(found::receiverEscapes);
    }

    /** What kind of use lets an object escape, for the exception model's reasons: {@code call <target>}, a node kind and a field, or a node kind. */
    static String escapeKind(Node use) {
        if (use instanceof CallTargetNode target && target.targetMethod() != null) {
            return "call " + target.targetMethod().format("%H.%n(%p)");
        }
        String kind = simpleClassName(use);
        if (use instanceof AccessFieldNode access) {
            return kind + " " + access.field().format("%H.%n");
        }
        return kind;
    }

    /** What kind of node blocks, for blockers.txt and the exception model's check; null when nothing is kept. */
    private static String blockerKind(Node n) {
        if (!keepWhy()) {
            return null;
        }
        return n instanceof ForeignCall call ? simpleClassName(n) + " " + call.getDescriptor().getName() : simpleClassName(n);
    }

    /** Receives what {@link #scan} finds in a node, before anything is looked up. */
    private interface Scanned {
        /** A field read or write; {@code ordered} for a volatile access. */
        void field(ResolvedJavaField field, boolean read, boolean ordered);

        /** A read or write of array elements of one kind. */
        void elements(JavaKind kind, boolean read);

        void allocates();

        /**
         * A call, by its outermost call site in the flows ({@link #flowBci}) and its target;
         * {@code onThis} if its receiver is the method's own (exception model only).
         */
        void call(int flowBci, ResolvedJavaMethod target, boolean onThis);

        /** Exception model: a lock or unlock of the method's own receiver; {@code what} as for {@link #synchronizes}. */
        void synchronizesOnThis(String what);

        /** Exception model: the receiver may escape the method; {@code why} names a kind of use that lets it (once per kind). */
        void receiverEscapes(String why);

        /** A node that acquires, releases, or both; {@code what} names its kind for blockers.txt, or is null. */
        void synchronizes(String what);

        /** A node that may kill any location; {@code what} names its kind for blockers.txt, or is null. */
        void unknown(String what);

        void kills(LocationIdentity location);
    }

    /** Records what {@link #scan} finds into one method's facts, checking each call against the method's final type flows. */
    private static final class Named implements Scanned {
        private final Facts f;
        private final AnalysisUniverse universe;
        private final Map<FlowKey, List<InvokeTypeFlow>> flows;
        private final boolean compiled;

        Named(Facts f, AnalysisUniverse universe, Map<FlowKey, List<InvokeTypeFlow>> flows, boolean compiled) {
            this.f = f;
            this.universe = universe;
            this.flows = flows;
            this.compiled = compiled;
        }

        @Override
        public void field(ResolvedJavaField field, boolean read, boolean ordered) {
            if (!read) {
                written(field);
            }
            if (ordered) {
                // A volatile read is an acquire, a volatile write a release.
                f.block(keepWhy() ? "volatile " + field.format("%H.%n") : null);
            }
        }

        private void written(ResolvedJavaField field) {
            AnalysisField analysisField = analysisField(universe, field);
            if (analysisField != null) {
                f.writes.add(analysisField);
            } else {
                UNKNOWN_FIELDS.incrementAndGet();
                f.block(keepWhy() ? "unknown-field " + field.format("%H.%n") : null);
            }
        }

        @Override
        public void elements(JavaKind kind, boolean read) {
            if (!read) {
                f.writes.add(arrayKind(kind));
            }
        }

        @Override
        public void allocates() {
            f.allocates = true;
        }

        @Override
        public void call(int flowBci, ResolvedJavaMethod target, boolean onThis) {
            FlowKey key = new FlowKey(flowBci, analysisMethod(universe, target));
            if (f.thisKeys != null) {
                (onThis ? f.thisKeys : f.otherKeys).add(key);
            }
            // No flow, a disabled flow, or no callees: the analysis found no target.
            List<InvokeTypeFlow> found = flows.get(key);
            boolean noTarget = found == null || found.stream().noneMatch(InvokeTypeFlow::isFlowEnabled) || found.stream().allMatch(flow -> flow.getOriginalCallees().isEmpty());
            // In compiled code a call whose flow the analysis has but never enabled or resolved can't
            // execute; a call with no flow at all is a call into code the analysis can't see.
            if (noTarget && !(compiled && found != null)) {
                f.block(keepWhy() ? "unresolved " + (target == null ? "<indirect>" : target.format("%H.%n(%p)")) : null);
            }
        }

        @Override
        public void synchronizesOnThis(String what) {
            f.blockOnThis(what == null ? null : "sync-this " + what);
        }

        @Override
        public void receiverEscapes(String why) {
            f.thisEscapes = true;
            if (f.escapes == null) {
                f.escapes = new TreeSet<>();
            }
            f.escapes.add(why);
        }

        @Override
        public void synchronizes(String what) {
            f.block(what == null ? null : "sync " + what);
        }

        @Override
        public void unknown(String what) {
            f.block(what == null ? null : "unknown " + what);
        }

        @Override
        public void kills(LocationIdentity location) {
            if (location.isInit()) {
                f.allocates = true;
            } else if (location.isImmutable()) {
                // Nothing writes it after initialization.
            } else if (location instanceof FieldLocationIdentity field) {
                written(field.getField());
            } else {
                f.writes.add(arrayKindOf(location) instanceof JavaKind kind ? kind : location);
            }
        }
    }

    /** The kind that stands for an array of {@code kind}: boolean and byte arrays share one location in the kill sets, as in {@link StableNames#arrayPartition}. */
    private static JavaKind arrayKind(JavaKind kind) {
        return kind == JavaKind.Boolean ? JavaKind.Byte : kind;
    }

    /** The array kind whose elements {@code location} is, or null if it is no array's. */
    private static JavaKind arrayKindOf(LocationIdentity location) {
        if (NamedLocationIdentity.isArrayLocation(location)) {
            for (JavaKind kind : JavaKind.values()) {
                if (NamedLocationIdentity.getArrayLocation(kind) == location) {
                    return arrayKind(kind);
                }
            }
        }
        return null;
    }

    /**
     * Keeps what {@link #scan} found in a graph during the analysis, by reference, to be replayed
     * later when the flows are final. Keeps only what the kill sets need, so no plain reads.
     */
    private static final class Recorded implements Scanned {
        private final ArrayList<Consumer<Scanned>> found = new ArrayList<>();
        private boolean allocates;

        @Override
        public void field(ResolvedJavaField field, boolean read, boolean ordered) {
            if (!read || ordered) {
                found.add(to -> to.field(field, read, ordered));
            }
        }

        @Override
        public void elements(JavaKind kind, boolean read) {
            if (!read) {
                found.add(to -> to.elements(kind, false));
            }
        }

        @Override
        public void allocates() {
            allocates = true;
        }

        @Override
        public void call(int flowBci, ResolvedJavaMethod target, boolean onThis) {
            found.add(to -> to.call(flowBci, target, onThis));
        }

        @Override
        public void synchronizesOnThis(String what) {
            found.add(to -> to.synchronizesOnThis(what));
        }

        @Override
        public void receiverEscapes(String why) {
            found.add(to -> to.receiverEscapes(why));
        }

        @Override
        public void synchronizes(String what) {
            found.add(to -> to.synchronizes(what));
        }

        @Override
        public void unknown(String what) {
            found.add(to -> to.unknown(what));
        }

        @Override
        public void kills(LocationIdentity location) {
            found.add(to -> to.kills(location));
        }

        /** Replays the recorded findings into {@code to}, in the order scan found them. */
        void replay(Scanned to) {
            if (allocates) {
                to.allocates();
            }
            found.forEach(event -> event.accept(to));
        }
    }

    /** The facts of one method. */
    static final class Facts {
        final AnalysisMethod method;
        /** Whether its graph was read. */
        boolean analysed;
        boolean allocates;
        /**
         * Whether it has an acquire or a release, a call the analysis found no target for, or a memory
         * effect with no name (no graph after the analysis included): a call to it may write anything.
         */
        boolean blocks;
        /** Measurement only ({@link #diagnoseBlockers}): why it blocks, a kind and a detail each; null if it doesn't, or nothing is kept. */
        Set<String> blockers;
        /** The fields ({@link AnalysisField}), array kinds ({@link JavaKind}) and VM locations ({@link LocationIdentity}) it writes. */
        final Set<Object> writes = new HashSet<>();
        /** Every target the analysis considers possible for its calls. */
        final Set<AnalysisMethod> callees = new HashSet<>();

        /** Exception model: whether it blocks for a reason other than a lock of its own receiver. */
        boolean otherBlocks;
        /** Exception model: whether its receiver may escape it ({@link ObjectUses}), and the kinds of use that let it. */
        boolean thisEscapes;
        Set<String> escapes;
        /** Exception model: the targets of its calls on its own receiver, and of its other calls (a target may be in both). */
        final Set<AnalysisMethod> thisCallees;
        final Set<AnalysisMethod> otherCallees;
        /** Exception model, while the facts are collected: the flow positions of its calls on its receiver, and of the others. */
        final Set<FlowKey> thisKeys;
        final Set<FlowKey> otherKeys;

        Facts(AnalysisMethod method) {
            this.method = method;
            boolean model = exceptionModel != null && !method.isStatic();
            this.thisCallees = model ? new HashSet<>() : Set.of();
            this.otherCallees = model ? new HashSet<>() : Set.of();
            this.thisKeys = model ? new HashSet<>() : null;
            this.otherKeys = model ? new HashSet<>() : null;
        }

        /** Something in it forces a call to it to kill everything; {@code why} is kept for blockers.txt unless null. */
        void block(String why) {
            otherBlocks = true;
            because(why);
        }

        /** Exception model: a lock or unlock of its own receiver, which blocks only while another thread may see the receiver. */
        void blockOnThis(String why) {
            because(why);
        }

        private void because(String why) {
            blocks = true;
            if (why != null) {
                if (blockers == null) {
                    blockers = new TreeSet<>();
                }
                blockers.add(why);
            }
        }
    }

    /**
     * Nodes that kill or read memory only for Graal's bookkeeping: the start and handler-entry states,
     * creating an exception on a throwing path, and an array length (which never changes).
     */
    private static boolean isBookkeeping(Node n) {
        return n instanceof StartNode || n instanceof ExceptionObjectNode || n instanceof BytecodeExceptionNode || n instanceof ArrayLengthNode;
    }

    /**
     * Handles any other memory node by what Graal declares it kills. Synchronization (an ordered
     * access, a lock, a fence, an atomic update) is an acquire, a release or both. Any other kill of
     * any location is an unknown effect.
     */
    private static void effects(Node n, Scanned found) {
        if (synchronizes(n)) {
            found.synchronizes(blockerKind(n));
            return;
        }
        if (MemoryKill.isMemoryKill(n)) {
            LocationIdentity[] killed = MemoryKill.isMultiMemoryKill(n) ? MemoryKill.asMultiMemoryKill(n).getKilledLocationIdentities()
                            : new LocationIdentity[]{MemoryKill.asSingleMemoryKill(n).getKilledLocationIdentity()};
            if (Arrays.stream(killed).anyMatch(LocationIdentity::isAny)) {
                found.unknown(blockerKind(n));
                return;
            }
            for (LocationIdentity killedLocation : killed) {
                found.kills(killedLocation);
            }
        }
    }

    /**
     * Whether a node synchronizes under the Java memory model: a lock enter or exit, an ordered load
     * or store, an atomic update, a fence or another ordering node. After an acquire, this thread may
     * see what other threads wrote before their release; after a release, other threads may see what
     * this thread wrote before it. An opaque access does neither (counting it is merely conservative).
     */
    private static boolean synchronizes(Node n) {
        if (n instanceof MonitorEnter || n instanceof MonitorExit) {
            return true;
        }
        if (n instanceof OrderedMemoryAccess ordered && ordered.ordersMemoryAccesses()) {
            return true;
        }
        String kind = simpleClassName(n);
        return kind.contains("Monitor") || kind.contains("CompareAndSwap") || kind.contains("CompareAndExchange") || kind.contains("Atomic") ||
                        kind.contains("Membar") || kind.contains("Fence");
    }

    /** The simple name of an object's class, as the node kinds are tested by it. */
    private static String simpleClassName(Object object) {
        // Checkstyle: allow Class.getSimpleName
        return object.getClass().getSimpleName();
        // Checkstyle: disallow Class.getSimpleName
    }

    /**
     * A method's name in kills.txt: class, name and descriptor. Hidden classes are named by content
     * instead of address once {@link #nameMethods} has run.
     */
    public static String methodKey(ResolvedJavaMethod method) {
        return StableNames.methodKey(method);
    }

    /** A field's name in kills.txt; hidden classes by content. */
    public static String fieldName(ResolvedJavaField field) {
        return StableNames.fieldName(field);
    }
}
