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
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.Consumer;
import java.util.function.Function;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.AbstractAnalysisEngine;
import com.oracle.graal.pointsto.PointsToAnalysis;
import com.oracle.graal.pointsto.flow.AnalysisParsedGraph;
import com.oracle.graal.pointsto.flow.InvokeTypeFlow;
import com.oracle.graal.pointsto.flow.MethodFlowsGraph;
import com.oracle.graal.pointsto.flow.MethodTypeFlowBuilder;
import com.oracle.graal.pointsto.flow.StoreFieldTypeFlow;
import com.oracle.graal.pointsto.flow.TypeFlow;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.graal.pointsto.meta.AnalysisUniverse;
import com.oracle.graal.pointsto.meta.PointsToAnalysisMethod;
import com.oracle.graal.pointsto.phases.InlineBeforeAnalysis;

import jdk.graal.compiler.debug.DebugContext;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.graph.NodeSourcePosition;
import jdk.graal.compiler.nodes.FieldLocationIdentity;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.NamedLocationIdentity;
import jdk.graal.compiler.nodes.StartNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.extended.BytecodeExceptionNode;
import jdk.graal.compiler.nodes.extended.MonitorEnter;
import jdk.graal.compiler.nodes.extended.MonitorExit;
import jdk.graal.compiler.nodes.extended.RawLoadNode;
import jdk.graal.compiler.nodes.extended.RawStoreNode;
import jdk.graal.compiler.nodes.java.AbstractNewObjectNode;
import jdk.graal.compiler.nodes.java.AccessFieldNode;
import jdk.graal.compiler.nodes.java.AccessIndexedNode;
import jdk.graal.compiler.nodes.java.ArrayLengthNode;
import jdk.graal.compiler.nodes.java.ExceptionObjectNode;
import jdk.graal.compiler.nodes.java.FinalFieldBarrierNode;
import jdk.graal.compiler.nodes.java.LoadFieldNode;
import jdk.graal.compiler.nodes.java.LoadIndexedNode;
import jdk.graal.compiler.nodes.java.StoreFieldNode;
import jdk.graal.compiler.nodes.memory.AbstractWriteNode;
import jdk.graal.compiler.nodes.memory.MemoryAccess;
import jdk.graal.compiler.nodes.memory.MemoryKill;
import jdk.graal.compiler.nodes.memory.OrderedMemoryAccess;
import jdk.graal.compiler.nodes.memory.ReadNode;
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
 * allocates, the targets of its calls, whether it acquires or releases (a lock, a volatile access, a
 * fence, an atomic update), and memory effects that have no name (which make it kill everything).
 * They come from the graph the analysis built the method's type flows from, recorded while the
 * analysis ran ({@link #recordDuringAnalysis}), and from the method's final type flows. A method
 * without a recording has its graph decoded again after the analysis.
 */
public final class PointsToExport {

    private PointsToExport() {
    }

    /** VM locations that appear in the facts (e.g. {@code vm:TLAB.top}), by name, so the feature can map names back to Graal locations. */
    public static final Map<String, LocationIdentity> VM_LOCATIONS = new ConcurrentHashMap<>();

    /** Time per step in nanoseconds (facts, recording, kill sets) for the last run of {@link #killSets}. */
    public static final Map<String, Long> STEP_NANOS = new ConcurrentHashMap<>();

    /** Per method, what its graph contained when the analysis built its flows; null when not recording. */
    private static volatile Map<AnalysisMethod, Recorded> recorded;

    /** Time spent recording, summed over the analysis threads. */
    private static final AtomicLong RECORDING_NANOS = new AtomicLong();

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
                for (Node n : graph.getNodes()) {
                    scan(n, method.isConstructor(), found);
                }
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
     * Collects the facts of every reachable method and returns each method's kill set as a
     * {@code kills.txt} line (see {@link KillSetComputation}). The facts come from the graphs recorded
     * during the analysis when {@link #recordDuringAnalysis} was called, and from graphs decoded again
     * otherwise. Works on a finished analysis.
     * <p>
     * {@code compiled}: the graphs will be compiled into an image, so a call the analysis found no
     * target for can never execute.
     */
    public static List<String> killSets(PointsToAnalysis bb, AnalysisUniverse universe, boolean compiled) {
        STEP_NANOS.clear();
        long start = System.nanoTime();
        // Name hidden classes first: names are keys, and keys decide the output order.
        StableNames.nameHiddenClasses(universe.getTypes());
        Map<AnalysisMethod, Recorded> recordedGraphs = recorded;
        Facts facts = facts(universe, method -> recordedGraphs != null && recordedGraphs.get(method) instanceof Recorded graph ? recalled(method, graph, compiled)
                        : collect(bb, method, compiled));
        if (recordedGraphs != null) {
            STEP_NANOS.put("recording (summed over the analysis' threads)", RECORDING_NANOS.get());
            start = step("recorded facts", start);
        } else {
            start = step("facts", start);
        }
        List<String> kills = KillSetComputation.lines(facts);
        step("kill sets", start);
        return kills;
    }

    /** Adds the time since {@code start} to the named step and returns the current time. */
    private static long step(String name, long start) {
        long now = System.nanoTime();
        STEP_NANOS.merge(name, now - start, Long::sum);
        return now;
    }

    /**
     * Collects the facts of every reachable method with type flows, in parallel. Each method's facts
     * are independent and merged into sorted maps, so the result does not depend on thread order.
     */
    private static Facts facts(AnalysisUniverse universe, Function<PointsToAnalysisMethod, Facts> collector) {
        Facts found = new Facts();
        universe.getMethods().parallelStream()
                        .filter(method -> method.isReachable() && method instanceof PointsToAnalysisMethod ptm && ptm.getTypeFlow().flowsGraphCreated())
                        .map(method -> collector.apply((PointsToAnalysisMethod) method))
                        .toList()
                        .forEach(found::merge);
        return found;
    }

    /** The facts of one method, replayed from the graph recorded during the analysis. */
    private static Facts recalled(PointsToAnalysisMethod ptm, Recorded graph, boolean compiled) {
        Facts f = new Facts();
        String name = methodKey(ptm);
        f.analysed.add(name);
        graph.replay(new Named(f, name, flows(ptm), compiled));
        flowFacts(ptm, name, f);
        return f;
    }

    /**
     * The facts of one method from its graph decoded again after the analysis. A graph that fails to
     * decode (a plugin that only works before Native Image seals its registries) leaves the method
     * with an unknown effect: without a graph it may touch anything.
     */
    private static Facts collect(PointsToAnalysis bb, PointsToAnalysisMethod ptm, boolean compiled) {
        Facts f = new Facts();
        String name = methodKey(ptm);
        StructuredGraph body;
        try {
            body = analysisGraph(bb, ptm);
        } catch (VirtualMachineError e) {
            throw e;
        } catch (Throwable t) {
            add(f.unknown, name, "no graph after the analysis (" + simpleClassName(t) + ")");
            body = null;
        }
        if (body != null) {
            f.analysed.add(name);
            Named found = new Named(f, name, flows(ptm), compiled);
            for (Node n : body.getNodes()) {
                scan(n, ptm.isConstructor(), found);
            }
        }
        flowFacts(ptm, name, f);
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
    private static void flowFacts(PointsToAnalysisMethod ptm, String name, Facts f) {
        MethodFlowsGraph graph = ptm.getTypeFlow().getMethodFlowsGraph();
        for (TypeFlow<?> flow : graph.flows()) {
            if (flow instanceof StoreFieldTypeFlow store) {
                add(f.writes, name, StableNames.fieldName(store.field()));
            }
        }

        for (InvokeTypeFlow invoke : graph.getInvokes()) {
            for (AnalysisMethod callee : invoke.getOriginalCallees()) {
                add(f.callees, name, methodKey(callee));
            }
        }
    }

    /**
     * A method's invoke flows by the position the analysis gives them: for an invoke inlined
     * before it, the outermost call site, which more than one invoke may share.
     */
    private static Map<String, List<InvokeTypeFlow>> flows(PointsToAnalysisMethod method) {
        Map<String, List<InvokeTypeFlow>> flows = new HashMap<>();
        for (InvokeTypeFlow flow : method.getTypeFlow().getMethodFlowsGraph().getInvokes()) {
            flows.computeIfAbsent(flowKey(flow.getBci(), flow.getTargetMethod()), k -> new ArrayList<>()).add(flow);
        }
        return flows;
    }

    /** The key of the flows of a call to {@code target} at the outermost call site {@code bci}. */
    private static String flowKey(int bci, ResolvedJavaMethod target) {
        return bci + " " + methodKey(target);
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
     * node is not named here; {@code found} names it, now or after the analysis.
     */
    private static void scan(Node n, boolean constructor, Scanned found) {
        if (n instanceof AccessFieldNode access) {
            found.field(access.field(), access instanceof LoadFieldNode, access.ordersMemoryAccesses(), bci(n));
        } else if (n instanceof AccessIndexedNode access) {
            found.elements(access.elementKind(), access instanceof LoadIndexedNode);
        } else if (n instanceof BasicArrayCopyNode copy && copy.getElementKind() != null) {
            found.elements(copy.getElementKind(), true);
            found.elements(copy.getElementKind(), false);
        } else if (n instanceof BasicArrayCopyNode) {
            // Graal can't tell the element kind, so it says the copy kills anything. But System.arraycopy
            // only writes array elements, never a field: record a read and a write of every kind.
            for (JavaKind kind : List.of(JavaKind.Byte, JavaKind.Char, JavaKind.Short, JavaKind.Int, JavaKind.Long, JavaKind.Float, JavaKind.Double, JavaKind.Object)) {
                found.elements(kind, true);
                found.elements(kind, false);
            }
        } else if (n instanceof AbstractNewObjectNode || n instanceof CommitAllocationNode) {
            found.allocates();
        } else if (n instanceof ObjectClone) {
            // Graal says a clone kills anything. It writes only the new object, which no caller can have
            // read.
            found.allocates();
        } else if (n instanceof Invoke invoke) {
            found.call(flowBci(invoke), invoke.getTargetMethod(), bci(n));
        } else if (n instanceof FinalFieldBarrierNode && constructor) {
            // A constructor's final-field barrier orders the stores before its object is published;
            // a call's kill set doesn't need it.
        } else if ((MemoryKill.isMemoryKill(n) || n instanceof MemoryAccess) && !isBookkeeping(n)) {
            effects(n, found);
        }
    }

    /** The node's innermost bytecode index, or -1. */
    private static int bci(Node n) {
        if (n instanceof ValueNode value) {
            NodeSourcePosition position = value.getNodeSourcePosition();
            return position == null ? -1 : position.getBCI();
        }
        return -1;
    }

    /** A position as used in fact labels: " at bci N". */
    private static String at(int bci) {
        return " at bci " + bci;
    }

    /** Receives what {@link #scan} finds in a node, before anything is named. */
    private interface Scanned {
        /** A field read or write; {@code ordered} for a volatile access. */
        void field(ResolvedJavaField field, boolean read, boolean ordered, int bci);

        /** A read or write of array elements of one kind. */
        void elements(JavaKind kind, boolean read);

        void allocates();

        /** A call, by its outermost call site in the flows ({@link #flowBci}) and its target. */
        void call(int flowBci, ResolvedJavaMethod target, int bci);

        /** A node that synchronizes, by its class's simple name. */
        void synchronizes(String node, int bci, boolean acquires, boolean releases);

        /** A node that may kill any location. */
        void unknown(String node, int bci);

        void kills(LocationIdentity location);
    }

    /** Records what {@link #scan} finds into one method's facts, checking each call against the method's final type flows. */
    private static final class Named implements Scanned {
        private final Facts f;
        private final String method;
        private final Map<String, List<InvokeTypeFlow>> flows;
        private final boolean compiled;

        Named(Facts f, String method, Map<String, List<InvokeTypeFlow>> flows, boolean compiled) {
            this.f = f;
            this.method = method;
            this.flows = flows;
            this.compiled = compiled;
        }

        @Override
        public void field(ResolvedJavaField field, boolean read, boolean ordered, int bci) {
            String name = StableNames.fieldName(field);
            if (!read) {
                add(f.writes, method, name);
            }
            if (ordered) {
                // A volatile read is an acquire, a volatile write a release.
                add(read ? f.acquires : f.releases, method, "volatile " + (read ? "read of " : "write of ") + name + at(bci));
            }
        }

        @Override
        public void elements(JavaKind kind, boolean read) {
            if (!read) {
                add(f.writes, method, StableNames.arrayPartition(kind));
            }
        }

        @Override
        public void allocates() {
            f.allocates.add(method);
        }

        @Override
        public void call(int flowBci, ResolvedJavaMethod target, int bci) {
            // No flow, a disabled flow, or no callees: the analysis found no target.
            List<InvokeTypeFlow> found = flows.get(flowKey(flowBci, target));
            String why = found == null ? "no flow"
                            : found.stream().noneMatch(InvokeTypeFlow::isFlowEnabled) ? "disabled"
                                            : found.stream().allMatch(flow -> flow.getOriginalCallees().isEmpty()) ? "no callees" : null;
            // In compiled code a call whose flow the analysis has but never enabled or resolved can't
            // execute; a call with no flow at all is a call into code the analysis can't see.
            if (why != null && !(compiled && found != null)) {
                add(f.unresolved, method, methodKey(target) + at(bci) + " (" + why + ")");
            }
        }

        @Override
        public void synchronizes(String node, int bci, boolean acquires, boolean releases) {
            if (acquires) {
                add(f.acquires, method, node + at(bci));
            }
            if (releases) {
                add(f.releases, method, node + at(bci));
            }
        }

        @Override
        public void unknown(String node, int bci) {
            add(f.unknown, method, node + at(bci));
        }

        @Override
        public void kills(LocationIdentity location) {
            if (location.isInit()) {
                f.allocates.add(method);
            } else if (location(location) instanceof String written) {
                add(written.startsWith("vm:") ? f.vmWrites : f.writes, method, written);
            }
        }
    }

    /**
     * Keeps what {@link #scan} found in a graph during the analysis, by reference, to be replayed
     * later when names are stable and the flows are final. Keeps only what the kill sets need, so no
     * plain reads.
     */
    private static final class Recorded implements Scanned {
        private final ArrayList<Consumer<Scanned>> found = new ArrayList<>();
        private boolean allocates;

        @Override
        public void field(ResolvedJavaField field, boolean read, boolean ordered, int bci) {
            if (!read || ordered) {
                found.add(to -> to.field(field, read, ordered, bci));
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
        public void call(int flowBci, ResolvedJavaMethod target, int bci) {
            found.add(to -> to.call(flowBci, target, bci));
        }

        @Override
        public void synchronizes(String node, int bci, boolean acquires, boolean releases) {
            found.add(to -> to.synchronizes(node, bci, acquires, releases));
        }

        @Override
        public void unknown(String node, int bci) {
            found.add(to -> to.unknown(node, bci));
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

    /** The facts of one method, or of all methods once merged, keyed by method name. */
    static final class Facts {
        /** Per method: the fields and array kinds it writes. */
        final TreeMap<String, TreeSet<String>> writes = new TreeMap<>();
        /** Per method: the VM locations it writes ({@code vm:} names). */
        final TreeMap<String, TreeSet<String>> vmWrites = new TreeMap<>();
        /** Per method: every target the analysis considers possible for its calls. */
        final TreeMap<String, TreeSet<String>> callees = new TreeMap<>();
        /** The methods whose graph was read. */
        final TreeSet<String> analysed = new TreeSet<>();
        final TreeSet<String> allocates = new TreeSet<>();
        /** Per method: its memory effects that have no name. */
        final TreeMap<String, TreeSet<String>> unknown = new TreeMap<>();
        /** Per method: its acquires and releases; each may order this thread with another. */
        final TreeMap<String, TreeSet<String>> acquires = new TreeMap<>();
        final TreeMap<String, TreeSet<String>> releases = new TreeMap<>();
        /** Per method: the calls the analysis found no target for. */
        final TreeMap<String, TreeSet<String>> unresolved = new TreeMap<>();

        void merge(Facts other) {
            for (var pair : List.of(List.of(writes, other.writes), List.of(vmWrites, other.vmWrites), List.of(callees, other.callees),
                            List.of(unknown, other.unknown), List.of(acquires, other.acquires), List.of(releases, other.releases),
                            List.of(unresolved, other.unresolved))) {
                pair.get(1).forEach((m, facts) -> pair.get(0).computeIfAbsent(m, k -> new TreeSet<>()).addAll(facts));
            }
            analysed.addAll(other.analysed);
            allocates.addAll(other.allocates);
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
     * access, a lock, a fence, an atomic update) becomes an acquire, a release or both. Any other kill
     * of any location is an unknown effect.
     */
    private static void effects(Node n, Scanned found) {
        Synchronization synchronization = synchronization(n);
        if (synchronization != null) {
            found.synchronizes(simpleClassName(n), bci(n), synchronization.acquires(), synchronization.releases());
            return;
        }
        if (MemoryKill.isMemoryKill(n)) {
            LocationIdentity[] killed = MemoryKill.isMultiMemoryKill(n) ? MemoryKill.asMultiMemoryKill(n).getKilledLocationIdentities()
                            : new LocationIdentity[]{MemoryKill.asSingleMemoryKill(n).getKilledLocationIdentity()};
            if (Arrays.stream(killed).anyMatch(LocationIdentity::isAny)) {
                found.unknown(simpleClassName(n), bci(n));
                return;
            }
            for (LocationIdentity killedLocation : killed) {
                found.kills(killedLocation);
            }
        }
    }

    /**
     * What a synchronizing node does under the Java memory model. After an acquire, this thread may
     * see what other threads wrote before their release; after a release, other threads may see what
     * this thread wrote before it.
     */
    private record Synchronization(boolean acquires, boolean releases) {
        static final Synchronization ACQUIRE = new Synchronization(true, false);
        static final Synchronization RELEASE = new Synchronization(false, true);
        static final Synchronization BOTH = new Synchronization(true, true);
    }

    /**
     * Whether and how a node synchronizes; null if it doesn't. A lock enter acquires and a lock exit
     * releases. An ordered load acquires and an ordered store releases. An opaque access does neither
     * (counting it is merely conservative). Atomic updates, fences and other ordering nodes do both.
     */
    private static Synchronization synchronization(Node n) {
        if (n instanceof MonitorEnter) {
            return Synchronization.ACQUIRE;
        }
        if (n instanceof MonitorExit) {
            return Synchronization.RELEASE;
        }
        if (n instanceof OrderedMemoryAccess ordered && ordered.ordersMemoryAccesses()) {
            if (n instanceof LoadFieldNode || n instanceof ReadNode || n instanceof RawLoadNode) {
                return Synchronization.ACQUIRE;
            }
            if (n instanceof StoreFieldNode || n instanceof AbstractWriteNode || n instanceof RawStoreNode) {
                return Synchronization.RELEASE;
            }
            return Synchronization.BOTH;
        }
        String kind = simpleClassName(n);
        boolean synchronizes = kind.contains("Monitor") || kind.contains("CompareAndSwap") || kind.contains("CompareAndExchange") || kind.contains("Atomic") ||
                        kind.contains("Membar") || kind.contains("Fence");
        return synchronizes ? Synchronization.BOTH : null;
    }

    /** The simple name of an object's class, as the facts name nodes and errors by it. */
    private static String simpleClassName(Object object) {
        // Checkstyle: allow Class.getSimpleName
        return object.getClass().getSimpleName();
        // Checkstyle: disallow Class.getSimpleName
    }

    /**
     * A method's name in the facts and in kills.txt: class, name and descriptor. Hidden classes
     * are named by content instead of address, as of the last {@link #killSets}.
     */
    public static String methodKey(ResolvedJavaMethod method) {
        return StableNames.methodKey(method);
    }

    /** A field's name in the facts; hidden classes as in {@link #methodKey}. */
    public static String fieldName(ResolvedJavaField field) {
        return StableNames.fieldName(field);
    }

    /**
     * A location's name in the facts: a field, an array kind, or {@code vm:} plus the name of a VM
     * location (e.g. {@code vm:TLAB.top}). Null for an immutable location.
     */
    private static String location(LocationIdentity location) {
        if (location.isImmutable()) {
            return null;
        }
        if (location instanceof FieldLocationIdentity field) {
            return StableNames.fieldName(field.getField());
        }
        if (NamedLocationIdentity.isArrayLocation(location)) {
            for (JavaKind kind : JavaKind.values()) {
                if (NamedLocationIdentity.getArrayLocation(kind) == location) {
                    return StableNames.arrayPartition(kind);
                }
            }
        }
        String name = "vm:" + location;
        VM_LOCATIONS.put(name, location);
        return name;
    }

    private static void add(TreeMap<String, TreeSet<String>> facts, String method, String fact) {
        facts.computeIfAbsent(method, k -> new TreeSet<>()).add(fact);
    }
}
