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

import java.io.IOException;
import java.io.PrintStream;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.io.UncheckedIOException;
import java.lang.reflect.Modifier;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.LongAdder;
import java.util.function.Function;
import java.util.function.Supplier;

import org.graalvm.collections.EconomicMap;
import org.graalvm.collections.Equivalence;
import org.graalvm.collections.MapCursor;
import org.graalvm.collections.UnmodifiableMapCursor;
import org.graalvm.nativeimage.ImageSingletons;
import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.PointsToAnalysis;
import com.oracle.graal.pointsto.absint.AnalysisLimits;
import com.oracle.graal.pointsto.absint.FactApplier;
import com.oracle.graal.pointsto.absint.FieldFacts;
import com.oracle.graal.pointsto.absint.MethodAnalysis;
import com.oracle.graal.pointsto.absint.MethodEnvironment;
import com.oracle.graal.pointsto.absint.MethodResult;
import com.oracle.graal.pointsto.absint.ProgramAnalysis;
import com.oracle.graal.pointsto.absint.StampSemantics;
import com.oracle.graal.pointsto.export.KillSetTable;
import com.oracle.graal.pointsto.flow.AnalysisParsedGraph;
import com.oracle.graal.pointsto.meta.AnalysisField;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.svm.common.meta.MethodVariant;
import com.oracle.svm.core.UninterruptibleAnnotationUtils;
import com.oracle.svm.core.feature.InternalFeature;
import com.oracle.svm.core.graal.nodes.LoweredDeadEndNode;
import com.oracle.svm.core.imagelayer.ImageLayerBuildingSupport;
import com.oracle.svm.core.nodes.SubstrateMethodCallTargetNode;
import com.oracle.svm.core.snippets.SnippetRuntime;
import com.oracle.svm.core.util.UserError;
import com.oracle.svm.hosted.FeatureImpl;
import com.oracle.svm.hosted.analysis.Inflation;
import com.oracle.svm.hosted.code.SubstrateCompilationDirectives;
import com.oracle.svm.hosted.meta.HostedField;
import com.oracle.svm.hosted.meta.HostedMethod;
import com.oracle.svm.hosted.sideeffects.SideEffectAnalysisFeature;
import com.oracle.svm.shared.option.AccumulatingLocatableMultiOptionValue;
import com.oracle.svm.shared.feature.AutomaticallyRegisteredFeature;
import com.oracle.svm.shared.option.HostedOptionKey;

import jdk.graal.compiler.core.common.type.IntegerStamp;
import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.core.common.type.VoidStamp;
import jdk.graal.compiler.debug.DebugContext;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.AbstractBeginNode;
import jdk.graal.compiler.nodes.AbstractFixedGuardNode;
import jdk.graal.compiler.nodes.BinaryOpLogicNode;
import jdk.graal.compiler.nodes.ConstantNode;
import jdk.graal.compiler.nodes.EncodedGraph;
import jdk.graal.compiler.nodes.FieldLocationIdentity;
import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.FixedWithNextNode;
import jdk.graal.compiler.nodes.FrameState;
import jdk.graal.compiler.nodes.GraphEncoder;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.LogicConstantNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.NodeView;
import jdk.graal.compiler.nodes.ParameterNode;
import jdk.graal.compiler.nodes.ReturnNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.UnaryOpLogicNode;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.graal.compiler.nodes.extended.BytecodeExceptionNode;
import jdk.graal.compiler.nodes.extended.ForeignCallNode;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.graal.compiler.options.Option;
import jdk.graal.compiler.options.OptionStability;
import jdk.graal.compiler.printer.GraalDebugHandlersFactory;
import jdk.vm.ci.meta.JavaKind;
import jdk.vm.ci.meta.JavaMethodProfile;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.TriState;

/**
 * Runs the abstract interpretation with {@link StampSemantics} on the graph of every method the
 * static analysis kept, just before compilation, and prints what it finds: each method alone
 * ({@link MethodAnalysis}), and then across methods ({@link ProgramAnalysis}), over the call graph
 * points-to found. It changes nothing: this is how the analysis is tried on real graphs (does it
 * fail, give up, take long, find anything) before its results are used.
 * <p>
 * The counts compare with what the graph already knows: an {@code if} counts as decided beyond the
 * stamps only if its condition is not already decided by its inputs' own stamps.
 */
@AutomaticallyRegisteredFeature
public final class AbstractInterpretationFeature implements InternalFeature {

    public static final class Options {
        @Option(help = "Run the abstract interpretation before compilation, within each method and across methods, and print what it finds. It changes nothing yet.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> AbstractInterpretation = new HostedOptionKey<>(false);

        @Option(help = "With AbstractInterpretation, also print what the analysis across methods found in each method whose name, as in java.lang.String.indexOf(String, int), contains this string. Can be repeated.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<AccumulatingLocatableMultiOptionValue.Strings> AbstractInterpretationExplain = new HostedOptionKey<>(AccumulatingLocatableMultiOptionValue.Strings.build());

        @Option(help = "With AbstractInterpretation, take a method's results across methods from the last phase when its inputs did not change. Turning it off changes only the cost.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> AbstractInterpretationReuse = new HostedOptionKey<>(true);

        @Option(help = "With AbstractInterpretation, run the analysis across methods a second time without reuse and print where its tables differ from the first: they should not.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> AbstractInterpretationCheckReuse = new HostedOptionKey<>(false);

        @Option(help = "What AbstractInterpretation does with what it finds: report (only print it), check (code found never to run fails with a message if it does run) " +
                        "or apply (ifs found to always go the same way are folded, code found never to run is removed).", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> AbstractInterpretationFacts = new HostedOptionKey<>("report");

        @Option(help = "With AbstractInterpretation, also track what the fields of each method's parameters hold, set by stores and passed from callers, and keep it across " +
                        "calls that the side-effect analysis' kill sets show don't write those fields (-H:+SideEffectAnalysis -H:SideEffectAnalysisKillSets=build). " +
                        "Without kill sets, every call forgets them.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> AbstractInterpretationFieldFacts = new HostedOptionKey<>(false);

        @Option(help = "With AbstractInterpretation, write every explicit check (null, bounds, cast, division and the others) the analysis across methods finds to always pass to this file.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> AbstractInterpretationChecksFile = new HostedOptionKey<>("");
    }

    @Override
    public boolean isInConfiguration(IsInConfigurationAccess access) {
        return Options.AbstractInterpretation.getValue();
    }

    @Override
    public void beforeCompilation(BeforeCompilationAccess a) {
        FeatureImpl.BeforeCompilationAccessImpl access = (FeatureImpl.BeforeCompilationAccessImpl) a;
        Inflation bb = access.getUniverse().getBigBang();
        long start = System.nanoTime();
        KillSetTable killSets = null;
        if (ImageSingletons.contains(SideEffectAnalysisFeature.class)) {
            killSets = ImageSingletons.lookup(SideEffectAnalysisFeature.class).killSetTable();
        }
        ImageProgram program = new ImageProgram(bb, Options.AbstractInterpretationFieldFacts.getValue(), killSets);
        String facts = Options.AbstractInterpretationFacts.getValue();
        UserError.guarantee(List.of("report", "check", "apply").contains(facts), "-H:AbstractInterpretationFacts must be report, check or apply, not %s", facts);
        Applier applier = facts.equals("report") || program.everythingOpen != null ? null : new Applier(bb, facts.equals("apply"));
        Report report = new Report(Options.AbstractInterpretationExplain.getValue().values(), applier);
        ProgramAnalysis.Limits defaults = ProgramAnalysis.Limits.DEFAULT;
        ProgramAnalysis.Limits limits = new ProgramAnalysis.Limits(defaults.maxPhases(), defaults.wideningDelay(), defaults.roundsPerRecursiveMethod(),
                        Options.AbstractInterpretationReuse.getValue());
        ProgramAnalysis<Stamp> analysis = new ProgramAnalysis<>(program, StampSemantics.INSTANCE, AnalysisLimits.DEFAULT, limits, report, true);
        try {
            analysis.run();
        } catch (Throwable t) {
            /* An experimental report must not break the build. */
            System.out.println("Abstract interpretation failed:");
            t.printStackTrace(System.out);
            return;
        }
        report.print(System.out, analysis, System.nanoTime() - start);
        if (program.fieldFacts) {
            System.out.println(program.killSets == null ? "  field facts: on, without kill sets, so every call forgets them"
                            : "  field facts: on, with the kill sets of " + program.killSets.size() + " methods");
        }
        String checksFile = Options.AbstractInterpretationChecksFile.getValue();
        if (!checksFile.isEmpty()) {
            report.writeChecks(Path.of(checksFile));
        }
        if (Options.AbstractInterpretationCheckReuse.getValue()) {
            long checkStart = System.nanoTime();
            ProgramAnalysis<Stamp> again = new ProgramAnalysis<>(program, StampSemantics.INSTANCE, AnalysisLimits.DEFAULT,
                            new ProgramAnalysis.Limits(defaults.maxPhases(), defaults.wideningDelay(), defaults.roundsPerRecursiveMethod(), !limits.reuse()), new ProgramAnalysis.Listener<>() {
                            }, true);
            again.run();
            List<String> differences = analysis.tableDifferences(again);
            System.out.printf("  check: the analysis %s reuse, in %.1fs, ends with %s%n", limits.reuse() ? "without" : "with", (System.nanoTime() - checkStart) / 1e9,
                            differences.isEmpty() ? "the same tables" : "different tables:");
            for (String difference : differences) {
                System.out.println("    " + difference);
            }
        }
        if (applier != null) {
            applier.neverCalled(program, analysis);
            applier.store();
            applier.print(System.out);
        } else if (!facts.equals("report")) {
            System.out.println("  facts not used: " + program.everythingOpen);
        }
    }

    /**
     * The image's methods and calls, as {@link ProgramAnalysis} sees them: every method that has an
     * analyzed graph and can run on its own, and the callees points-to found for each call.
     */
    private static final class ImageProgram implements ProgramAnalysis.Program {

        private final Inflation bb;
        private final List<AnalysisMethod> methods;
        /** Methods some outside code may call through a virtual call: implementations of virtual roots. */
        private final Set<AnalysisMethod> implementVirtualRoots = Collections.newSetFromMap(new ConcurrentHashMap<>());
        /** Why every method is open, or null if that depends on the method. */
        private final String everythingOpen;
        private final Map<AnalysisMethod, Collection<AnalysisMethod>> implementations = new ConcurrentHashMap<>();
        /** Whether fields of parameters get facts ({@link FieldFacts}). */
        final boolean fieldFacts;
        /** What each method may write, from the side-effect analysis; null if it didn't work them out. */
        final KillSetTable killSets;
        /** The fields each method may write, as {@link #writes} gives them; empty for "anything". */
        private final Map<AnalysisMethod, Optional<Set<ResolvedJavaField>>> writes = new ConcurrentHashMap<>();

        ImageProgram(Inflation bb, boolean fieldFacts, KillSetTable killSets) {
            this.bb = bb;
            this.fieldFacts = fieldFacts;
            this.killSets = killSets;
            boolean variants = false;
            List<AnalysisMethod> kept = new ArrayList<>();
            for (AnalysisMethod method : bb.getUniverse().getMethods()) {
                if (method.isVirtualRootMethod()) {
                    implementVirtualRoots.addAll(method.collectMethodImplementations(false));
                }
                if (method.getAnalyzedGraph() == null) {
                    continue;
                }
                if (!MethodVariant.isOriginalMethod(method)) {
                    variants = true;
                } else if (method.isImplementationInvoked()) {
                    /* The others are inlined wherever they are called: they never run on their own. */
                    kept.add(method);
                }
            }
            /* A fixed order, so that the results do not depend on how the parallel analysis went. */
            EconomicMap<AnalysisMethod, String> names = EconomicMap.create(Equivalence.IDENTITY, kept.size());
            for (AnalysisMethod method : kept) {
                names.put(method, method.format("%H.%n(%P)%R"));
            }
            kept.sort(Comparator.comparing(names::get));
            methods = kept;
            if (!bb.getHostVM().isClosedTypeWorld()) {
                everythingOpen = "open type world";
            } else if (ImageLayerBuildingSupport.buildingImageLayer()) {
                everythingOpen = "layered image";
            } else if (variants) {
                everythingOpen = "method variants for runtime compilation";
            } else {
                everythingOpen = null;
            }
        }

        @Override
        public List<AnalysisMethod> methods() {
            return methods;
        }

        @Override
        public String openReason(ResolvedJavaMethod m) {
            if (everythingOpen != null) {
                return everythingOpen;
            }
            AnalysisMethod method = (AnalysisMethod) m;
            if (method.isDirectRootMethod()) {
                /* Entry points, foreign call targets, reflection, JNI, method pointers, class initializers. */
                return "root";
            } else if (method.isVirtualRootMethod() || implementVirtualRoots.contains(method)) {
                return "implements a virtual root";
            } else if (method.isNativeEntryPoint()) {
                return "native entry point";
            } else if (method.isIntrinsicMethod()) {
                return "intrinsic";
            } else if (method.isClassInitializer()) {
                return "class initializer";
            }
            return null;
        }

        @Override
        public <T> T withGraph(ResolvedJavaMethod method, Function<StructuredGraph, T> action) {
            try (DebugContext debug = new DebugContext.Builder(bb.getOptions(), new GraalDebugHandlersFactory(bb.getSnippetReflectionProvider())).build()) {
                return action.apply(((AnalysisMethod) method).decodeAnalyzedGraph(debug, null));
            }
        }

        @Override
        public Collection<AnalysisMethod> callees(Invoke invoke) {
            if (!(invoke.callTarget() instanceof MethodCallTargetNode callTarget)) {
                /* A call through a function pointer: whoever made the pointer registered its target as a root. */
                return null;
            }
            AnalysisMethod target = (AnalysisMethod) callTarget.targetMethod();
            if (callTarget.invokeKind().isDirect()) {
                return List.of(target);
            }
            if (everythingOpen != null) {
                /* Other layers or run-time compiled code may add implementations. */
                return null;
            }
            if (callTarget instanceof SubstrateMethodCallTargetNode substrateCallTarget) {
                /* In a closed world, the profile points-to gave the call lists all its callees. */
                JavaMethodProfile profile = substrateCallTarget.getStaticMethodProfile();
                if (profile != null && profile.getNotRecordedProbability() == 0.0) {
                    List<AnalysisMethod> callees = new ArrayList<>();
                    for (JavaMethodProfile.ProfiledMethod profiled : profile.getMethods()) {
                        /* Strengthening runs once the hosted universe exists, so it names hosted methods. */
                        ResolvedJavaMethod callee = profiled.getMethod();
                        callees.add(callee instanceof HostedMethod hosted ? hosted.getWrapped() : (AnalysisMethod) callee);
                    }
                    return callees;
                }
            }
            /* Every implementation of the target that can run: the methods its vtable slot can hold. */
            return implementations.computeIfAbsent(target, t -> t.collectMethodImplementations(false));
        }

        /**
         * An instance field nothing outside the analyzed code writes: not through {@code Unsafe} or
         * reflection (which registers fields as unsafe accessed), not through JNI or for the GC
         * (registered as accessed), and not volatile.
         */
        @Override
        public boolean tracksField(ResolvedJavaField f) {
            if (!fieldFacts || everythingOpen != null || !(f instanceof AnalysisField field) || !(bb instanceof PointsToAnalysis analysis)) {
                return false;
            }
            return !field.isStatic() && !Modifier.isVolatile(field.getModifiers()) && analysis.isClosed(field) && !field.isUnsafeAccessed() && field.getAccessedReason() == null;
        }

        @Override
        public Set<? extends ResolvedJavaField> writes(ResolvedJavaMethod method) {
            if (killSets == null) {
                return null;
            }
            return writes.computeIfAbsent((AnalysisMethod) method, this::fieldsWritten).orElse(null);
        }

        /** The fields in a method's kill set; empty for {@code any} or a method without one. */
        private Optional<Set<ResolvedJavaField>> fieldsWritten(AnalysisMethod method) {
            Object[] written = killSets.writes(method);
            if (written == null) {
                return Optional.empty();
            }
            Set<ResolvedJavaField> fields = new HashSet<>();
            for (Object location : written) {
                if (location instanceof AnalysisField field) {
                    fields.add(field);
                } else if (location instanceof FieldLocationIdentity fieldLocation) {
                    ResolvedJavaField field = fieldLocation.getField();
                    fields.add(field instanceof HostedField hosted ? hosted.getWrapped() : field);
                } else if (location instanceof LocationIdentity identity && identity.isAny()) {
                    return Optional.empty();
                } else if (!(location instanceof JavaKind) && !(location instanceof LocationIdentity)) {
                    /* Array elements (a kind), allocation and the VM's state change no field of the program; anything else might. */
                    return Optional.empty();
                }
            }
            return Optional.of(Set.copyOf(fields));
        }
    }

    /** Counts what the analysis finds, method by method, and prints it. */
    private static final class Report implements ProgramAnalysis.Listener<Stamp> {

        private final Tally within = new Tally();
        private final List<String> explain = new ArrayList<>();
        private final List<String> explanations = Collections.synchronizedList(new ArrayList<>());
        private final Tally across = new Tally();
        /** Per method, the ifs (by their place among the graph's ifs) decided within the method. */
        private final Map<ResolvedJavaMethod, BitSet> decidedWithin = new ConcurrentHashMap<>();
        private final LongAdder newlyDecided = new LongAdder();
        private final LongAdder parameters = new LongAdder();
        private final LongAdder narrowerIntegerParameters = new LongAdder();
        private final LongAdder constantParameters = new LongAdder();
        private final LongAdder narrowerOtherParameters = new LongAdder();
        private final LongAdder callResults = new LongAdder();
        private final LongAdder narrowerIntegerResults = new LongAdder();
        private final LongAdder constantResults = new LongAdder();
        private final LongAdder narrowerOtherResults = new LongAdder();
        private final LongAdder failed = new LongAdder();
        private final List<String> newlyDecidedExamples = Collections.synchronizedList(new ArrayList<>());
        private final List<ResolvedJavaMethod> neverCalled = Collections.synchronizedList(new ArrayList<>());
        private final List<String> failures = Collections.synchronizedList(new ArrayList<>());
        /** Loads a field fact narrowed, and those of them with an array length. */
        private final LongAdder fieldLoads = new LongAdder();
        private final LongAdder fieldLengths = new LongAdder();
        /** Explicit checks (an if whose failing side throws) found to always pass beyond the stamps, by kind. */
        private final Map<String, LongAdder> passingChecks = new ConcurrentHashMap<>();
        /** One line per explicit check found to always pass, for the checks file. */
        private final List<String> checkLines = Collections.synchronizedList(new ArrayList<>());

        private final Applier applier;

        Report(List<String> explain, Applier applier) {
            this.applier = applier;
            for (String part : explain) {
                if (!part.isBlank()) {
                    this.explain.add(part.strip());
                }
            }
        }

        @Override
        public void withinMethod(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<Stamp> result) {
            BitSet decided = new BitSet();
            within.record(method, graph, result, decided);
            decidedWithin.put(method, decided);
        }

        @Override
        public void acrossMethods(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<Stamp> result, MethodEnvironment<Stamp> environment) {
            String methodName = name(method);
            for (String part : explain) {
                if (methodName.contains(part)) {
                    explanations.add(explanation(method, graph, result, environment));
                    break;
                }
            }
            BitSet decided = new BitSet();
            across.record(method, graph, result, decided);
            BitSet before = decidedWithin.get(method);
            if (before != null) {
                decided.andNot(before);
                newlyDecided.add(decided.cardinality());
                if (!decided.isEmpty()) {
                    int i = 0;
                    for (IfNode ifNode : graph.getNodes(IfNode.TYPE)) {
                        if (decided.get(i++)) {
                            newlyDecidedExamples.add(name(method) + ": " + ifNode + " " + ifNode.condition() + " is always " + result.outcome(ifNode));
                            break;
                        }
                    }
                }
            }
            for (ParameterNode parameter : graph.getNodes(ParameterNode.TYPE)) {
                if (!hasValueUsages(parameter)) {
                    /* Unused, or replaced by a constant when points-to's results were applied. */
                    continue;
                }
                parameters.increment();
                count(parameter, environment.parameter(parameter), narrowerIntegerParameters, constantParameters, narrowerOtherParameters);
            }
            for (Node node : graph.getNodes()) {
                if (node instanceof Invoke invoke && node instanceof ValueNode value && hasValueUsages(value) && result.isReachable(invoke.asFixedNode())) {
                    callResults.increment();
                    count(value, environment.invokeResult(invoke), narrowerIntegerResults, constantResults, narrowerOtherResults);
                }
            }
            UnmodifiableMapCursor<ValueNode, FieldFacts.Fact<Stamp>> loads = result.fieldLoads().getEntries();
            while (loads.advance()) {
                fieldLoads.increment();
                if (loads.getValue().length() != null) {
                    fieldLengths.increment();
                }
            }
            recordChecks(method, graph, result);
            if (applier != null) {
                /* Last: this changes the graph the result describes. */
                applier.apply((AnalysisMethod) method, result, environment);
            }
        }

        /**
         * The explicit checks of {@code graph} that always pass: reachable ifs whose side found never
         * to run throws a bytecode exception (null, bounds, cast, division by zero, ...). Each is
         * named by where its exception would be thrown, outermost caller last, as in the compiled
         * code's listings.
         */
        private void recordChecks(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<Stamp> result) {
            for (IfNode ifNode : graph.getNodes(IfNode.TYPE)) {
                TriState outcome = result.outcome(ifNode);
                if (!outcome.isKnown() || !result.isReachable(ifNode)) {
                    continue;
                }
                BytecodeExceptionNode exception = exceptionAfter(ifNode.getSuccessor(!outcome.toBoolean()));
                if (exception == null) {
                    continue;
                }
                boolean byStamps = decidedByStamps(ifNode.condition()).isKnown();
                String kind = exception.getExceptionKind().name();
                if (!byStamps) {
                    passingChecks.computeIfAbsent(kind, k -> new LongAdder()).increment();
                }
                checkLines.add(name(method) + "\t" + place(exception.stateAfter()) + "\t" + kind + "\t" + (byStamps ? "stamps" : "analysis"));
            }
        }

        /** The bytecode exception thrown right at the start of {@code begin}'s code, if any. */
        private static BytecodeExceptionNode exceptionAfter(AbstractBeginNode begin) {
            FixedNode node = begin.next();
            for (int i = 0; i < 3 && node != null; i++) {
                if (node instanceof BytecodeExceptionNode exception) {
                    return exception;
                }
                node = node instanceof FixedWithNextNode withNext ? withNext.next() : null;
            }
            return null;
        }

        /** {@code Class.method(Params)@bci}, then the callers it was inlined into, each after a {@code <}. */
        private static String place(FrameState state) {
            StringBuilder place = new StringBuilder();
            for (FrameState frame = state; frame != null; frame = frame.outerFrameState()) {
                place.append(place.isEmpty() ? "" : " < ").append(frame.getMethod().format("%h.%n(%p)")).append('@').append(frame.bci);
            }
            return place.isEmpty() ? "?" : place.toString();
        }

        void writeChecks(Path file) {
            List<String> lines = new ArrayList<>(checkLines);
            Collections.sort(lines);
            lines.add(0, "# method\tplace of the exception\tkind\tdecided by");
            try {
                Files.write(file, lines);
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
        }

        @Override
        public void neverCalled(ResolvedJavaMethod method) {
            neverCalled.add(method);
        }

        @Override
        public void failed(ResolvedJavaMethod method, Throwable failure) {
            failed.increment();
            if (failures.size() < 5) {
                StringWriter trace = new StringWriter();
                failure.printStackTrace(new PrintWriter(trace));
                failures.add(name(method) + ": " + trace);
            }
        }

        /** Counts a value narrower than the node's own stamp, as the analysis uses it. */
        private static void count(ValueNode node, Stamp given, LongAdder narrowerIntegers, LongAdder constants, LongAdder narrowerOthers) {
            if (given == null) {
                return;
            }
            Stamp own = node.stamp(NodeView.DEFAULT);
            Stamp value = own.isCompatible(given) ? own.join(given) : own;
            if (value.equals(own) || value.isEmpty()) {
                return;
            }
            if (value instanceof IntegerStamp) {
                narrowerIntegers.increment();
                if (value.asConstant() != null) {
                    constants.increment();
                }
            } else {
                narrowerOthers.increment();
            }
        }

        /**
         * What the analysis says about one method: its parameters, and block by block, each if with
         * its inputs' values and outcome, each guard, and each call with its arguments and result.
         */
        private static String explanation(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<Stamp> result, MethodEnvironment<Stamp> environment) {
            StringBuilder out = new StringBuilder("  explain ").append(name(method)).append(result.isComplete() ? "" : " (gave up: " + result.incompleteReason() + ")").append('\n');
            for (ParameterNode parameter : graph.getNodes(ParameterNode.TYPE)) {
                out.append("    parameter ").append(parameter.index()).append(": ").append(environment.parameter(parameter)).append(", stamp ").append(parameter.stamp(NodeView.DEFAULT)).append('\n');
            }
            if (!environment.fieldsAtEntry().isEmpty()) {
                out.append("    fields at entry: ").append(environment.fieldsAtEntry()).append('\n');
            }
            for (HIRBlock block : result.cfg().getBlocks()) {
                boolean reachable = result.isReachable(block);
                out.append("    block ").append(block.getId()).append(reachable ? "" : " never runs").append(", from");
                for (int i = 0; i < block.getPredecessorCount(); i++) {
                    out.append(' ').append(block.getPredecessorAt(i).getId());
                }
                out.append('\n');
                for (FixedNode node : block.getNodes()) {
                    if (node instanceof IfNode ifNode) {
                        out.append("      ").append(ifNode).append(' ').append(ifNode.condition()).append(inputs(ifNode.condition(), result, block)).append(": ")
                                        .append(reachable ? result.outcome(ifNode) : "-").append(", true to block ").append(result.cfg().blockFor(ifNode.trueSuccessor()).getId())
                                        .append(", false to block ").append(result.cfg().blockFor(ifNode.falseSuccessor()).getId()).append('\n');
                    } else if (node instanceof AbstractFixedGuardNode guard) {
                        out.append("      ").append(guard).append(guard.isNegated() ? " not " : " ").append(guard.condition()).append(inputs(guard.condition(), result, block)).append('\n');
                    } else if (node instanceof Invoke invoke) {
                        out.append("      ").append(node).append(' ').append(invoke.getTargetMethod() == null ? "?" : invoke.getTargetMethod().format("%H.%n")).append(" arguments ")
                                        .append(result.arguments(invoke)).append(" result ").append(node instanceof ValueNode && hasValueUsages((ValueNode) node) ? environment.invokeResult(invoke) : "-")
                                        .append('\n');
                    } else if (node instanceof ValueNode value && !(node instanceof AbstractBeginNode) && !(value.stamp(NodeView.DEFAULT) instanceof VoidStamp)) {
                        out.append("      ").append(node).append(" = ").append(reachable ? result.valueAtEntry(value, block) : "-").append(", stamp ").append(value.stamp(NodeView.DEFAULT));
                        FieldFacts.Fact<Stamp> fact = result.fieldLoads().get(value);
                        if (fact != null) {
                            out.append(", field fact ").append(fact);
                        }
                        if (reachable) {
                            for (Node input : node.inputs()) {
                                if (input instanceof ValueNode inputValue && !(input instanceof FrameState)) {
                                    out.append("; ").append(input).append(" (stamp ").append(inputValue.stamp(NodeView.DEFAULT)).append(") = ").append(result.valueAtEntry(inputValue, block));
                                }
                            }
                        }
                        out.append('\n');
                    }
                }
            }
            return out.toString();
        }

        private static String inputs(LogicNode condition, MethodResult<Stamp> result, HIRBlock block) {
            if (condition instanceof BinaryOpLogicNode binary) {
                return " (" + binary.getX() + " = " + result.valueAtEntry(binary.getX(), block) + ", " + binary.getY() + " = " + result.valueAtEntry(binary.getY(), block) + ")";
            } else if (condition instanceof UnaryOpLogicNode unary) {
                return " (" + unary.getValue() + " = " + result.valueAtEntry(unary.getValue(), block) + ")";
            }
            return "";
        }

        private static boolean hasValueUsages(ValueNode node) {
            for (Node usage : node.usages()) {
                if (!(usage instanceof FrameState)) {
                    return true;
                }
            }
            return false;
        }

        void print(PrintStream out, ProgramAnalysis<Stamp> analysis, long wallNanos) {
            out.printf("Abstract interpretation (stamps): %,d methods, %,d call sites, %.1fs%n", analysis.methodCount(), analysis.callSiteCount(), wallNanos / 1e9);
            StringBuilder steps = new StringBuilder();
            for (ProgramAnalysis.Phase phase : analysis.phases()) {
                String changed = phase.changedEntries() < 0 ? "" : String.format(", %,d entries changed", phase.changedEntries());
                steps.append(steps.isEmpty() ? "" : "; ").append(String.format("%s %,d analyses %.1fs%s", phase.name(), phase.analyses(), phase.nanos() / 1e9, changed));
            }
            out.println("  steps (stopped: " + analysis.stopReason() + "): " + steps);
            List<ProgramAnalysis.Phase> phases = analysis.phases();
            for (int i = 3; i < phases.size(); i++) {
                /* From the second phase of each table on: what still changes. */
                for (String example : phases.get(i).examples()) {
                    out.println("  changed in " + phases.get(i).name() + " (step " + i + "): " + example);
                }
            }
            StringBuilder open = new StringBuilder();
            int openCount = 0;
            MapCursor<String, Integer> cursor = analysis.openReasons().getEntries();
            while (cursor.advance()) {
                openCount += cursor.getValue();
                open.append(open.isEmpty() ? "" : ", ").append(cursor.getKey()).append(' ').append(String.format("%,d", cursor.getValue()));
            }
            out.printf("  open methods (parameters unknown) %,d: %s%n", openCount, open);
            out.printf("  never called: %,d; recursion: %,d components, the largest with %,d methods; failed: %,d%n", analysis.neverCalledCount(), analysis.recursiveComponentCount(),
                            analysis.largestRecursiveComponent(), failed.sum());
            out.printf("  %-58s %15s %15s%n", "", "within methods", "across methods");
            row(out, "methods analyzed", within.methods, across.methods);
            row(out, "  of which the analysis gave up on", within.incomplete, across.incomplete);
            row(out, "block visits", within.blockVisits, across.blockVisits);
            row(out, "unreachable blocks the graphs still have", within.unreachableBlocks, across.unreachableBlocks);
            row(out, "  in methods", within.methodsWithUnreachableBlocks, across.methodsWithUnreachableBlocks);
            row(out, "reachable ifs", within.ifs, across.ifs);
            row(out, "  always the same way", within.ifsDecided, across.ifsDecided);
            row(out, "  of which not decided by the graph's own stamps", within.ifsDecidedBeyondStamps, across.ifsDecidedBeyondStamps);
            row(out, "methods returning less than their graph's stamps say", within.narrowerReturns, across.narrowerReturns);
            row(out, "  of which return a constant", within.constantReturns, across.constantReturns);
            out.printf("  ifs decided across methods but not within: %,d%n", newlyDecided.sum());
            out.printf("  used parameters %,d: narrower than their stamps %,d integers (%,d constants), %,d others%n", parameters.sum(), narrowerIntegerParameters.sum(), constantParameters.sum(),
                            narrowerOtherParameters.sum());
            out.printf("  used results of reachable calls %,d: narrower than their stamps %,d integers (%,d constants), %,d others%n", callResults.sum(), narrowerIntegerResults.sum(),
                            constantResults.sum(), narrowerOtherResults.sum());
            if (fieldLoads.sum() > 0) {
                out.printf("  loads narrowed by field facts %,d, of which %,d with an array length%n", fieldLoads.sum(), fieldLengths.sum());
            }
            List<String> kinds = new ArrayList<>(passingChecks.keySet());
            Collections.sort(kinds);
            StringBuilder checks = new StringBuilder();
            for (String kind : kinds) {
                checks.append(checks.isEmpty() ? "" : ", ").append(kind).append(' ').append(String.format("%,d", passingChecks.get(kind).sum()));
            }
            out.println("  explicit checks found to always pass, not by the graph's stamps: " + (checks.isEmpty() ? "none" : checks));
            print(out, "newly decided", newlyDecidedExamples, 10);
            List<String> neverCalledLines = new ArrayList<>();
            for (ResolvedJavaMethod method : neverCalled) {
                StringBuilder line = new StringBuilder(name(method)).append("; called from");
                for (ResolvedJavaMethod caller : analysis.callers(method)) {
                    String state = analysis.parameters(caller) == null ? "never called" : analysis.openReason(caller) != null ? "open: " + analysis.openReason(caller) : "called";
                    line.append(' ').append(name(caller)).append(" (").append(state).append(')');
                }
                neverCalledLines.add(line.toString());
            }
            print(out, "never called", neverCalledLines, 20);
            print(out, "gave up within methods", within.incompleteReasons, 5);
            print(out, "gave up across methods", across.incompleteReasons, 5);
            print(out, "failed", failures, 5);
            List<String> sortedExplanations = new ArrayList<>(explanations);
            Collections.sort(sortedExplanations);
            sortedExplanations.forEach(out::print);
            List<Tally.Visits> most = new ArrayList<>(across.visits);
            most.sort(Comparator.comparingInt(Tally.Visits::visits).reversed().thenComparing(Tally.Visits::method));
            for (Tally.Visits visits : most.subList(0, Math.min(5, most.size()))) {
                out.printf("  most block visits: %s %,d blocks, %,d visits%n", visits.method(), visits.blocks(), visits.visits());
            }
        }

        private static void row(PrintStream out, String label, LongAdder within, LongAdder across) {
            out.printf("  %-58s %,15d %,15d%n", label, within.sum(), across.sum());
        }

        private static void print(PrintStream out, String label, List<String> lines, int limit) {
            List<String> sorted = new ArrayList<>(lines);
            Collections.sort(sorted);
            for (String line : sorted.subList(0, Math.min(limit, sorted.size()))) {
                out.println("  " + label + ": " + line);
            }
        }
    }

    /**
     * Puts the facts into the analyzed graphs, which the compiler compiles: in the final analysis of
     * each method, on the graph that analysis ran on, then encoded and kept until every analysis is
     * done. In check mode, code found never to run fails with a message if it runs; in apply mode,
     * decided ifs get a constant condition and code found never to run becomes a dead end.
     */
    private static final class Applier {

        private final Inflation bb;
        private final boolean apply;
        private final Map<AnalysisMethod, EncodedGraph> changed = new ConcurrentHashMap<>();
        private final LongAdder foldedIfs = new LongAdder();
        private final LongAdder sinks = new LongAdder();
        private final LongAdder values = new LongAdder();
        private final LongAdder neverCalled = new LongAdder();

        Applier(Inflation bb, boolean apply) {
            this.bb = bb;
            this.apply = apply;
        }

        void apply(AnalysisMethod method, MethodResult<Stamp> result, MethodEnvironment<Stamp> environment) {
            if (!result.isComplete()) {
                return;
            }
            /* The values first: changing the control flow makes the result stale. */
            List<FactApplier.ValueFact> valueFacts = FactApplier.valueFacts(result, environment);
            FactApplier.Applied applied = FactApplier.apply(result, apply, this::sink);
            int valueChanges = apply ? FactApplier.applyValues(valueFacts) : FactApplier.checkValues(valueFacts, this::sink);
            if (applied.changed() || valueChanges > 0) {
                foldedIfs.add(applied.foldedIfs());
                sinks.add(applied.sinks());
                values.add(valueChanges);
                changed.put(method, GraphEncoder.encodeSingleGraph(result.cfg().graph, AnalysisParsedGraph.HOST_ARCHITECTURE));
            }
        }

        /** Replaces the bodies of the methods the analysis found never to be called. */
        void neverCalled(ImageProgram program, ProgramAnalysis<Stamp> analysis) {
            for (AnalysisMethod method : program.methods()) {
                if (analysis.parameters(method) == null) {
                    program.withGraph(method, graph -> {
                        FactApplier.neverCalled(graph, this::sink);
                        changed.put(method, GraphEncoder.encodeSingleGraph(graph, AnalysisParsedGraph.HOST_ARCHITECTURE));
                        return null;
                    });
                    neverCalled.increment();
                }
            }
        }

        /** Hands the changed graphs to the compiler; after this, nothing analyzes them again. */
        void store() {
            changed.forEach(AnalysisMethod::setAnalyzedGraph);
        }

        void print(PrintStream out) {
            if (apply) {
                out.printf("  facts applied: %,d ifs folded, %,d places made dead ends, %,d integer values given to the compiler, %,d never-called methods' bodies removed, in %,d methods%n",
                                foldedIfs.sum(), sinks.sum(), values.sum(), neverCalled.sum(), changed.size());
            } else {
                out.printf("  facts checked: %,d places found never to run and %,d conditions on integer values fail with a message if wrong, and %,d never-called methods, in %,d methods%n",
                                sinks.sum(), values.sum(), neverCalled.sum(), changed.size());
            }
        }

        /**
         * A dead end; in check mode, a call that fails with the claim first, as strengthening does for
         * code it found unreachable when assertions are on. Uninterruptible methods may not be able to
         * reach the heap for the message, so they get the dead end only.
         */
        private FixedNode sink(StructuredGraph graph, Supplier<String> claim) {
            FixedNode deadEnd = graph.add(new LoweredDeadEndNode());
            if (apply || UninterruptibleAnnotationUtils.isUninterruptible(graph.method()) || SubstrateCompilationDirectives.isRuntimeCompiledMethod(graph.method()) ||
                            SubstrateCompilationDirectives.singleton().isRegisteredForDeoptTesting(graph.method())) {
                return deadEnd;
            }
            String message = "AbstractInterpretation check failed: " + name(graph.method()) + " ran where " + claim.get();
            ConstantNode messageNode = ConstantNode.forConstant(bb.getConstantReflectionProvider().forString(message), bb.getMetaAccess(), graph);
            ForeignCallNode call = graph.add(new ForeignCallNode(SnippetRuntime.UNSUPPORTED_FEATURE, messageNode));
            call.setNext(deadEnd);
            return call;
        }
    }

    /** What one column of the report counts. */
    private static final class Tally {

        private record Visits(String method, int blocks, int visits) {
        }

        final LongAdder methods = new LongAdder();
        final LongAdder incomplete = new LongAdder();
        final LongAdder blockVisits = new LongAdder();
        final LongAdder unreachableBlocks = new LongAdder();
        final LongAdder methodsWithUnreachableBlocks = new LongAdder();
        final LongAdder ifs = new LongAdder();
        final LongAdder ifsDecided = new LongAdder();
        final LongAdder ifsDecidedBeyondStamps = new LongAdder();
        final LongAdder narrowerReturns = new LongAdder();
        final LongAdder constantReturns = new LongAdder();
        final List<String> incompleteReasons = Collections.synchronizedList(new ArrayList<>());
        final List<Visits> visits = Collections.synchronizedList(new ArrayList<>());

        /** Counts one method's result; sets in {@code decided} the ifs decided beyond the stamps. */
        void record(ResolvedJavaMethod method, StructuredGraph graph, MethodResult<Stamp> result, BitSet decided) {
            methods.increment();
            blockVisits.add(result.blockVisits());
            visits.add(new Visits(name(method), result.cfg().getBlocks().length, result.blockVisits()));
            if (!result.isComplete()) {
                incomplete.increment();
                incompleteReasons.add(name(method) + ": " + result.incompleteReason());
                return;
            }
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
            int index = 0;
            for (IfNode ifNode : graph.getNodes(IfNode.TYPE)) {
                int i = index++;
                if (!result.isReachable(ifNode)) {
                    continue;
                }
                ifs.increment();
                if (result.outcome(ifNode).isKnown()) {
                    ifsDecided.increment();
                    if (decidedByStamps(ifNode.condition()).isUnknown()) {
                        ifsDecidedBeyondStamps.increment();
                        decided.set(i);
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
    }

    /** Whether the stamps of the condition's inputs alone decide it. */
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

    private static String name(ResolvedJavaMethod method) {
        return method.format("%H.%n(%p)");
    }
}
