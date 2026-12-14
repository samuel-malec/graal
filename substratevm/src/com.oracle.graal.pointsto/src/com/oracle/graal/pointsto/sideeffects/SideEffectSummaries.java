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
package com.oracle.graal.pointsto.sideeffects;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.ConcurrentHashMap;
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
 * Summarizes the memory side effects of each reachable method using the results of the points-to
 * analysis, and computes from these summaries each method's kill set: the memory a call to the
 * method may write, including through its callees ({@link KillSetComputation}).
 * <p>
 * A method's {@link MethodSummary summary} contains the fields and array element kinds it writes,
 * whether it allocates, the possible targets of its calls, and whether it contains an effect that
 * forces its kill set to be {@link LocationIdentity#any() any}:
 * <ul>
 * <li>a synchronizing operation (a monitor enter or exit, a volatile access, a fence, or an atomic
 * read-modify-write), which may order the current thread with another one,</li>
 * <li>a call for which the analysis found no target, or</li>
 * <li>a memory effect without a named location.</li>
 * </ul>
 * The summaries are built from the graphs from which the analysis built each method's type flows.
 * If {@link #recordDuringAnalysis} is called before the analysis, these graphs are scanned while
 * the analysis runs; otherwise they are decoded again afterwards. The possible targets of the calls
 * are taken from the final type flows.
 * <p>
 * Locations are represented by the analysis' own objects: {@link AnalysisField} for fields,
 * {@link JavaKind} for array elements, and {@link LocationIdentity} for all other locations.
 * <p>
 * If {@code rules} are given, the summaries also describe how each method uses its receiver, and
 * {@link KillSetComputation} adds a second kill set for calls on receivers that no other thread
 * can reference yet ({@link UnpublishedReceiverKillSets}).
 */
public final class SideEffectSummaries {

    /** Package prefixes of the classes that do not belong to the application by default. */
    private static final String[] PLATFORM_PACKAGES = {
                    "java.", "javax.", "jdk.", "sun.", "com.sun.",
                    "com.oracle.", "org.graalvm.",
                    "org.ietf.", "org.jcp.", "org.w3c.", "org.xml.",
    };

    /** The rules for unpublished receivers, or null if they are not tracked. */
    private final StackTraceRules rules;

    /** What each method's graph contained when the analysis built its type flows; null if not recording. */
    private volatile Map<AnalysisMethod, RecordedGraph> recordedGraphs;

    public SideEffectSummaries(StackTraceRules rules) {
        this.rules = rules;
    }

    /** Whether the reasons for a kill set of {@code any} are kept: {@link StackTraceRules} refer to them. */
    private boolean keepReasons() {
        return rules != null;
    }

    /**
     * Starts scanning each method's graph while the analysis builds the method's type flows, so
     * that the graphs need not be decoded again after the analysis. If the analysis builds a
     * method's flows again, the newer graph replaces the older one. A method whose graph could not
     * be scanned is decoded again after the analysis. Must be called before the analysis starts.
     */
    public void recordDuringAnalysis(PointsToAnalysis bb) {
        Map<AnalysisMethod, RecordedGraph> graphs = new ConcurrentHashMap<>();
        recordedGraphs = graphs;
        bb.setGraphListener((method, graph) -> {
            RecordedGraph recorded = new RecordedGraph();
            try {
                ValueNode receiver = receiver(method, graph);
                for (Node n : graph.getNodes()) {
                    scan(n, method.isConstructor(), receiver, recorded);
                }
                scanReceiverUses(method, receiver, recorded);
                graphs.put(method, recorded);
            } catch (RuntimeException e) {
                // The graph is decoded again after the analysis, where the problem is reported.
                graphs.remove(method);
            }
        });
    }

    /** Stops recording and releases the recorded graphs. */
    public void stopRecording(PointsToAnalysis bb) {
        bb.setGraphListener(null);
        recordedGraphs = null;
    }

    /**
     * Whether a class belongs to the application. {@code prefixes} is a comma-separated list of
     * class name prefixes; an empty list means every class outside the JDK and GraalVM, and
     * {@code *} means every class.
     */
    public static boolean isApplicationClass(String className, String prefixes) {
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
        for (String prefix : PLATFORM_PACKAGES) {
            if (className.startsWith(prefix)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Summarizes every reachable method and computes its kill set. Must be called after the
     * analysis has finished. The image is compiled afterwards, so a call whose type flow the
     * analysis created but never enabled cannot execute and does not force a kill set of
     * {@code any}.
     */
    public KillSetTable computeKillSets(PointsToAnalysis bb, AnalysisUniverse universe) {
        Map<AnalysisMethod, RecordedGraph> recorded = recordedGraphs;
        List<MethodSummary> summaries = universe.getMethods().parallelStream()
                        .filter(method -> method.isReachable() && method instanceof PointsToAnalysisMethod ptm && ptm.getTypeFlow().flowsGraphCreated())
                        .map(method -> (PointsToAnalysisMethod) method)
                        .map(method -> recorded != null && recorded.get(method) instanceof RecordedGraph graph ? summarizeRecorded(universe, method, graph)
                                        : summarizeDecoded(bb, universe, method))
                        .toList();
        return KillSetComputation.compute(summaries, rules);
    }

    /** Summarizes a method from the graph recorded during the analysis. */
    private MethodSummary summarizeRecorded(AnalysisUniverse universe, PointsToAnalysisMethod method, RecordedGraph graph) {
        MethodSummary summary = new MethodSummary(method, rules != null);
        summary.hasGraph = true;
        graph.replay(new Collector(summary, universe, invokeFlows(universe, method)));
        addTypeFlowFacts(universe, method, summary);
        return summary;
    }

    /**
     * Summarizes a method from its graph, decoded again after the analysis. A method whose graph
     * fails to decode (for example, because a plugin only works before the registries are sealed)
     * may have any effect.
     */
    private MethodSummary summarizeDecoded(PointsToAnalysis bb, AnalysisUniverse universe, PointsToAnalysisMethod method) {
        MethodSummary summary = new MethodSummary(method, rules != null);
        StructuredGraph graph;
        try {
            graph = analysisGraph(bb, method);
        } catch (VirtualMachineError e) {
            throw e;
        } catch (Throwable t) {
            summary.killAny(keepReasons() ? "no-graph" : null);
            graph = null;
        }
        if (graph != null) {
            summary.hasGraph = true;
            Collector collector = new Collector(summary, universe, invokeFlows(universe, method));
            ValueNode receiver = receiver(method, graph);
            for (Node n : graph.getNodes()) {
                scan(n, method.isConstructor(), receiver, collector);
            }
            scanReceiverUses(method, receiver, collector);
        }
        addTypeFlowFacts(universe, method, summary);
        return summary;
    }

    /** The graph from which the analysis built the method's type flows; null for a method without a body. */
    @SuppressWarnings("try")
    private static StructuredGraph analysisGraph(PointsToAnalysis bb, PointsToAnalysisMethod method) {
        AnalysisParsedGraph parsed = method.ensureGraphParsed(bb);
        if (parsed.getEncodedGraph() == null) {
            return null;
        }
        StructuredGraph graph = InlineBeforeAnalysis.decodeGraph(bb, method, parsed);
        try (DebugContext.Scope s = graph.getDebug().scope("SideEffectSummaries", graph)) {
            MethodTypeFlowBuilder.optimizeGraphBeforeAnalysis(bb, method, graph);
        } catch (Throwable e) {
            throw graph.getDebug().handle(e);
        }
        return graph;
    }

    /**
     * Adds what the method's type flows show beyond its graph: the stored fields, and the possible
     * targets of its calls.
     */
    private static void addTypeFlowFacts(AnalysisUniverse universe, PointsToAnalysisMethod method, MethodSummary summary) {
        MethodFlowsGraph flows = method.getTypeFlow().getMethodFlowsGraph();
        for (TypeFlow<?> flow : flows.flows()) {
            if (flow instanceof StoreFieldTypeFlow store) {
                summary.writes.add(store.field());
            }
        }
        for (InvokeTypeFlow invoke : flows.getInvokes()) {
            summary.callees.addAll(invoke.getOriginalCallees());
            if (summary.tracksReceiver()) {
                /*
                 * A call site that only belongs to calls on the receiver has its targets called on
                 * the receiver. Every other call site (including one shared with another call, or one
                 * that no call of the graph matched) has its targets called on other objects.
                 */
                CallSite site = new CallSite(invoke.getBci(), analysisMethod(universe, invoke.getTargetMethod()));
                if (summary.receiverCallSites.contains(site)) {
                    summary.receiverCallees.addAll(invoke.getOriginalCallees());
                }
                if (!summary.receiverCallSites.contains(site) || summary.otherCallSites.contains(site)) {
                    summary.otherCallees.addAll(invoke.getOriginalCallees());
                }
            }
        }
    }

    /**
     * Identifies an invoke type flow: the bytecode index of its outermost call site and its target
     * method. Invokes inlined before the analysis share the call site of the invoke they were inlined
     * into.
     */
    record CallSite(int bci, ResolvedJavaMethod target) {
    }

    /** The invoke type flows of a method by their call site. More than one flow may share a call site. */
    private static Map<CallSite, List<InvokeTypeFlow>> invokeFlows(AnalysisUniverse universe, PointsToAnalysisMethod method) {
        Map<CallSite, List<InvokeTypeFlow>> flows = new HashMap<>();
        for (InvokeTypeFlow flow : method.getTypeFlow().getMethodFlowsGraph().getInvokes()) {
            flows.computeIfAbsent(new CallSite(flow.getBci(), analysisMethod(universe, flow.getTargetMethod())), k -> new ArrayList<>()).add(flow);
        }
        return flows;
    }

    /** The analysis method for a call target, so that targets from graphs and from flows compare equal. */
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

    /** The analysis field for a field of a graph, or null if the analysis has none. */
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

    /** The bytecode index of the outermost call site of an invoke: where the analysis keeps its type flow. */
    private static int callSiteBci(Invoke invoke) {
        BytecodePosition position = invoke.asFixedNode().getNodeSourcePosition();
        while (position != null && position.getCaller() != null) {
            position = position.getCaller();
        }
        return position != null ? position.getBCI()
                        : AbstractAnalysisEngine.syntheticSourcePosition(invoke.asFixedNode(), invoke.asFixedNode().graph().method()).getBCI();
    }

    /**
     * Reports the memory effect of one node: field and array writes, allocations, calls,
     * synchronization, and the locations killed by any other memory node.
     */
    private void scan(Node n, boolean constructor, ValueNode receiver, Scanner found) {
        if (n instanceof AccessFieldNode access) {
            found.field(access.field(), access instanceof LoadFieldNode, access.ordersMemoryAccesses());
        } else if (n instanceof AccessIndexedNode access) {
            found.elements(access.elementKind(), access instanceof LoadIndexedNode);
        } else if (n instanceof BasicArrayCopyNode copy && copy.getElementKind() != null) {
            found.elements(copy.getElementKind(), false);
        } else if (n instanceof BasicArrayCopyNode) {
            /*
             * An array copy of unknown element kind kills any location, but it only ever writes array
             * elements, never a field.
             */
            for (JavaKind kind : List.of(JavaKind.Byte, JavaKind.Char, JavaKind.Short, JavaKind.Int, JavaKind.Long, JavaKind.Float, JavaKind.Double, JavaKind.Object)) {
                found.elements(kind, false);
            }
        } else if (n instanceof AbstractNewObjectNode || n instanceof CommitAllocationNode) {
            found.allocates();
        } else if (n instanceof ObjectClone) {
            // A clone kills any location, but it only writes the new object, which no caller can have read.
            found.allocates();
        } else if (n instanceof Invoke invoke) {
            found.call(callSiteBci(invoke), invoke.getTargetMethod(), receiver != null && invoke.callTarget() instanceof MethodCallTargetNode target && target.invokeKind().hasReceiver() &&
                            !target.arguments().isEmpty() && GraphUtil.unproxify(target.arguments().get(0)) == receiver);
        } else if (n instanceof FinalFieldBarrierNode && constructor) {
            // Orders the constructor's stores before its object is published; it writes nothing.
        } else if (receiver != null && n instanceof AccessMonitorNode monitor && GraphUtil.unproxify(monitor.object()) == receiver) {
            // Does not synchronize while no other thread can reference the receiver.
            found.monitorOnReceiver(reason(n));
        } else if ((MemoryKill.isMemoryKill(n) || n instanceof MemoryAccess) && !isBookkeeping(n)) {
            scanMemoryEffect(n, found);
        }
    }

    /** The method's receiver if uses of receivers are tracked, otherwise null. */
    private ValueNode receiver(AnalysisMethod method, StructuredGraph graph) {
        if (rules == null || method.isStatic()) {
            return null;
        }
        ParameterNode receiver = graph.getParameter(0);
        return receiver != null && receiver.isAlive() ? receiver : null;
    }

    /**
     * Reports every kind of use through which the receiver may become visible to other code
     * ({@link ObjectUses}). Returning the receiver is not such a use: the caller follows the
     * returned value. Neither is a call on the receiver: the callee is checked with its own summary.
     */
    private static void scanReceiverUses(AnalysisMethod method, ValueNode receiver, Scanner found) {
        if (receiver == null) {
            return;
        }
        Set<String> kinds = new TreeSet<>();
        ObjectUses.walk(receiver, type -> ObjectUses.mayBeReceiver(method.getDeclaringClass(), type), new ObjectUses.Visitor() {
            @Override
            public boolean callOn(MethodCallTargetNode target) {
                return true;
            }

            @Override
            public void escape(Node use, ValueNode alias) {
                if (!(use instanceof ReturnNode)) {
                    kinds.add(useKind(use));
                }
            }
        });
        kinds.forEach(found::receiverEscapes);
    }

    /** Describes a use: {@code "call " + key} for a call, otherwise the node class and, for a field access, the field. */
    private static String useKind(Node use) {
        if (use instanceof CallTargetNode target && target.targetMethod() != null) {
            return "call " + target.targetMethod().format("%H.%n(%p)");
        }
        String kind = simpleClassName(use);
        if (use instanceof AccessFieldNode access) {
            return kind + " " + access.field().format("%H.%n");
        }
        return kind;
    }

    /** Describes the node that causes a kill set of {@code any}, or null if reasons are not kept. */
    private String reason(Node n) {
        if (!keepReasons()) {
            return null;
        }
        return n instanceof ForeignCall call ? simpleClassName(n) + " " + call.getDescriptor().getName() : simpleClassName(n);
    }

    /** Receives the effects {@link #scan} finds, before anything is looked up in the analysis. */
    private interface Scanner {
        /** A field access; {@code ordered} for a volatile access. */
        void field(ResolvedJavaField field, boolean read, boolean ordered);

        /** An access to array elements of one kind. */
        void elements(JavaKind kind, boolean read);

        void allocates();

        /** A call; {@code onReceiver} if it is a call on the method's own receiver. */
        void call(int callSiteBci, ResolvedJavaMethod target, boolean onReceiver);

        /** A monitor operation on the method's own receiver. */
        void monitorOnReceiver(String reason);

        /** The receiver may become visible to other code through a use of this kind. */
        void receiverEscapes(String useKind);

        /** A node that synchronizes. */
        void synchronizes(String reason);

        /** A node that may kill any location. */
        void killsAny(String reason);

        void kills(LocationIdentity location);
    }

    /** Collects the effects {@link #scan} finds into a method summary, looking up calls in the method's final type flows. */
    private final class Collector implements Scanner {
        private final MethodSummary summary;
        private final AnalysisUniverse universe;
        private final Map<CallSite, List<InvokeTypeFlow>> flows;

        Collector(MethodSummary summary, AnalysisUniverse universe, Map<CallSite, List<InvokeTypeFlow>> flows) {
            this.summary = summary;
            this.universe = universe;
            this.flows = flows;
        }

        @Override
        public void field(ResolvedJavaField field, boolean read, boolean ordered) {
            if (!read) {
                written(field);
            }
            if (ordered) {
                // A volatile read is an acquire, a volatile write a release.
                summary.killAny(keepReasons() ? "volatile " + field.format("%H.%n") : null);
            }
        }

        private void written(ResolvedJavaField field) {
            AnalysisField analysisField = analysisField(universe, field);
            if (analysisField != null) {
                summary.writes.add(analysisField);
            } else {
                summary.killAny(keepReasons() ? "unknown-field " + field.format("%H.%n") : null);
            }
        }

        @Override
        public void elements(JavaKind kind, boolean read) {
            if (!read) {
                summary.writes.add(arrayKind(kind));
            }
        }

        @Override
        public void allocates() {
            summary.allocates = true;
        }

        @Override
        public void call(int callSiteBci, ResolvedJavaMethod target, boolean onReceiver) {
            CallSite site = new CallSite(callSiteBci, analysisMethod(universe, target));
            if (summary.tracksReceiver()) {
                (onReceiver ? summary.receiverCallSites : summary.otherCallSites).add(site);
            }
            /*
             * A call without a type flow is a call into code the analysis did not see. A call whose
             * flow was never enabled or resolved cannot execute in the compiled image.
             */
            if (flows.get(site) == null) {
                summary.killAny(keepReasons() ? "unresolved " + (target == null ? "<indirect>" : target.format("%H.%n(%p)")) : null);
            }
        }

        @Override
        public void monitorOnReceiver(String reason) {
            summary.killAnyOnReceiver(reason == null ? null : "sync-this " + reason);
        }

        @Override
        public void receiverEscapes(String useKind) {
            summary.addReceiverEscape(useKind);
        }

        @Override
        public void synchronizes(String reason) {
            summary.killAny(reason == null ? null : "sync " + reason);
        }

        @Override
        public void killsAny(String reason) {
            summary.killAny(reason == null ? null : "unknown " + reason);
        }

        @Override
        public void kills(LocationIdentity location) {
            if (location.isInit()) {
                summary.allocates = true;
            } else if (location.isImmutable()) {
                // Nothing writes it after initialization.
            } else if (location instanceof FieldLocationIdentity field) {
                written(field.getField());
            } else {
                summary.writes.add(arrayKindOf(location) instanceof JavaKind kind ? kind : location);
            }
        }
    }

    /** The array kind that represents arrays of {@code kind}: boolean and byte arrays share a location. */
    static JavaKind arrayKind(JavaKind kind) {
        return kind == JavaKind.Boolean ? JavaKind.Byte : kind;
    }

    /** The kind of the array elements {@code location} represents, or null if it is not an array location. */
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
     * Keeps the effects {@link #scan} found in a graph during the analysis, to be looked up when the
     * type flows are final. Reads are omitted, except for synchronizing ones.
     */
    private static final class RecordedGraph implements Scanner {
        private final ArrayList<Consumer<Scanner>> effects = new ArrayList<>();
        private boolean allocates;

        @Override
        public void field(ResolvedJavaField field, boolean read, boolean ordered) {
            if (!read || ordered) {
                effects.add(to -> to.field(field, read, ordered));
            }
        }

        @Override
        public void elements(JavaKind kind, boolean read) {
            if (!read) {
                effects.add(to -> to.elements(kind, false));
            }
        }

        @Override
        public void allocates() {
            allocates = true;
        }

        @Override
        public void call(int callSiteBci, ResolvedJavaMethod target, boolean onReceiver) {
            effects.add(to -> to.call(callSiteBci, target, onReceiver));
        }

        @Override
        public void monitorOnReceiver(String reason) {
            effects.add(to -> to.monitorOnReceiver(reason));
        }

        @Override
        public void receiverEscapes(String useKind) {
            effects.add(to -> to.receiverEscapes(useKind));
        }

        @Override
        public void synchronizes(String reason) {
            effects.add(to -> to.synchronizes(reason));
        }

        @Override
        public void killsAny(String reason) {
            effects.add(to -> to.killsAny(reason));
        }

        @Override
        public void kills(LocationIdentity location) {
            effects.add(to -> to.kills(location));
        }

        /** Replays the recorded effects in the order in which they were found. */
        void replay(Scanner to) {
            if (allocates) {
                to.allocates();
            }
            effects.forEach(effect -> effect.accept(to));
        }
    }

    /**
     * Nodes whose memory effects only serve Graal's bookkeeping: the start and exception handler
     * states, the creation of an exception on a throwing path, and array lengths, which never change.
     */
    private static boolean isBookkeeping(Node n) {
        return n instanceof StartNode || n instanceof ExceptionObjectNode || n instanceof BytecodeExceptionNode || n instanceof ArrayLengthNode;
    }

    /** Reports any other memory node by the locations it kills. */
    private void scanMemoryEffect(Node n, Scanner found) {
        if (synchronizes(n)) {
            found.synchronizes(reason(n));
            return;
        }
        if (MemoryKill.isMemoryKill(n)) {
            LocationIdentity[] killed = MemoryKill.isMultiMemoryKill(n) ? MemoryKill.asMultiMemoryKill(n).getKilledLocationIdentities()
                            : new LocationIdentity[]{MemoryKill.asSingleMemoryKill(n).getKilledLocationIdentity()};
            if (Arrays.stream(killed).anyMatch(LocationIdentity::isAny)) {
                found.killsAny(reason(n));
                return;
            }
            for (LocationIdentity location : killed) {
                found.kills(location);
            }
        }
    }

    /**
     * Whether a node synchronizes under the Java memory model: a monitor enter or exit, an ordered
     * access, an atomic read-modify-write, or a fence. Opaque accesses are counted as well, which is
     * conservative.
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

    private static String simpleClassName(Object object) {
        // Checkstyle: allow Class.getSimpleName
        return object.getClass().getSimpleName();
        // Checkstyle: disallow Class.getSimpleName
    }

    /** Identifies a method by its class, name and descriptor, for example {@code java.lang.Object.wait(J)V}. */
    public static String methodKey(ResolvedJavaMethod method) {
        if (method == null) {
            // An indirect call, for example of a C function, has no target method.
            return "<indirect>";
        }
        return method.format("%H.%n") + method.getSignature().toMethodDescriptor();
    }

    /**
     * Names a location: the field ({@code C.f}), the array kind ({@code int[]}, where
     * {@code byte[]} includes boolean arrays and {@code Object[]} all reference arrays),
     * {@code init}, or {@code vm:} followed by the name of a VM location.
     */
    static String locationName(Object location) {
        if (location instanceof AnalysisField field) {
            return field.format("%H.%n");
        }
        if (location instanceof JavaKind kind) {
            return switch (kind) {
                case Boolean, Byte -> "byte[]";
                case Object -> "Object[]";
                default -> kind.getJavaName() + "[]";
            };
        }
        LocationIdentity identity = (LocationIdentity) location;
        return identity.isInit() ? "init" : "vm:" + identity;
    }
}
