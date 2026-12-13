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
package com.oracle.svm.hosted.sideeffects;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.ListIterator;

import com.oracle.graal.pointsto.PointsToAnalysis;
import com.oracle.graal.pointsto.export.ExceptionModel;
import com.oracle.graal.pointsto.export.KillSetTable;
import com.oracle.graal.pointsto.export.PointsToExport;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.graal.pointsto.meta.AnalysisUniverse;
import com.oracle.svm.core.code.RuntimeCodeInstallation;
import com.oracle.svm.core.deopt.DeoptimizationSupport;
import com.oracle.svm.core.feature.InternalFeature;
import com.oracle.svm.core.graal.RuntimeCompilation;
import com.oracle.svm.core.graal.phases.RemoveUnwindPhase;
import com.oracle.svm.core.interpreter.InterpreterSupport;
import com.oracle.svm.core.jfr.HasJfrSupport;
import com.oracle.svm.core.util.UserError;
import com.oracle.svm.hosted.FeatureImpl;
import com.oracle.svm.shared.feature.AutomaticallyRegisteredFeature;
import com.oracle.svm.shared.option.HostedOptionKey;

import jdk.graal.compiler.options.Option;
import jdk.graal.compiler.options.OptionStability;
import jdk.graal.compiler.phases.BasePhase;
import jdk.graal.compiler.phases.Phase;
import jdk.graal.compiler.phases.tiers.HighTierContext;
import jdk.graal.compiler.phases.tiers.Suites;
import jdk.graal.compiler.phases.util.Providers;

/**
 * Narrows what calls may write, using the closed-world points-to analysis, so that Graal's own
 * memory optimizations (read elimination, floating reads, loop-invariant motion) work across calls
 * they can't see into. Enabled with {@code -H:+SideEffectAnalysis}; options are in {@link Options}.
 * <p>
 * One build goes like this:
 * <ol>
 * <li>While the points-to analysis runs, {@link PointsToExport} records what each method's graph
 * does to memory; after it, it adds each method's call targets and works out its kill set: what a
 * call to it may write, including through its callees, or {@code any} if that can't be bounded. See
 * {@link KillSets}.</li>
 * <li>Right after Native Image's inliners, {@link ApplySideEffectAnalysisPhase} gives every call
 * in the program's methods (inlined ones included) the union of its possible callees' kill sets.
 * Graal's existing phases then do the optimizing.</li>
 * <li>Optionally, overwritten stores are removed ({@link EliminateOverwrittenStoresPhase}).</li>
 * <li>At the end of the low tier, {@link CompiledCodeCounts} counts the loads, stores and calls
 * left in the program's methods, unless {@code -H:-SideEffectAnalysisCountLoads} (for builds whose
 * time is measured); {@code timings.txt} records what each step cost ({@link StepTimes}).</li>
 * </ol>
 * Every acquire and release (a lock, a volatile access, a fence, an atomic update) may order this
 * thread with another, so a method that has one, or calls one that has, writes {@code any}. With
 * {@code -H:+SideEffectAnalysisExceptionModel}, a lock of an object no other thread can see yet
 * doesn't count, which makes creating an exception narrower than {@code any}: see
 * {@link ExceptionModel}.
 * <p>
 * With {@code -H:Dump=:1}, the graph is dumped right after the calls are narrowed ("After applying
 * the side-effect analysis").
 * <p>
 * Every narrowed call also kills the VM state that a safepoint in a callee may change, as Native
 * Image's own safepoints do: notably the allocation buffer, which a GC resets. Allocations are
 * lowered after the memory graph is built, so without this kill an allocation after the call could
 * use a buffer pointer read before it. No call kills init memory: a callee initializes, publishes
 * and fences what it allocates before returning ({@code PublishWritesNode}), and
 * {@code InitMemoryVerificationPhase} would treat a kill of init memory as an initializing write
 * that needs a barrier.
 */
@AutomaticallyRegisteredFeature
public final class SideEffectAnalysisFeature implements InternalFeature {

    public static final class Options {
        @Option(help = "Narrow the memory each call may write, using the points-to analysis' view of its callees, so Graal's memory optimizations can work across calls.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysis = new HostedOptionKey<>(false);

        @Option(help = "Output directory: per-method counts of what Graal leaves, the time each step took, and kills.txt if asked for.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisOutput = new HostedOptionKey<>("side-effect-analysis");

        @Option(help = "Comma-separated class-name prefixes of the program: its methods get narrowed calls and are counted. " +
                        "Empty: every class outside the JDK, Native Image and Graal. *: every class in the image.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisProgram = new HostedOptionKey<>("");

        @Option(help = "Narrow the calls. Off: nothing is narrowed and the feature only counts what Graal leaves (the baseline).", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisNarrowCalls = new HostedOptionKey<>(true);

        @Option(help = "Also run OverwrittenStoreEliminationPhase on the program's methods, right after the calls are narrowed.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisEliminateOverwrittenStores = new HostedOptionKey<>(false);

        @Option(help = "Narrow calls only in methods with these comma-separated name prefixes (as kills.txt names methods). For debugging.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisOnlyMethods = new HostedOptionKey<>("");

        @Option(help = "Don't narrow calls in methods with these comma-separated name prefixes (as kills.txt names methods). For debugging.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisSkipMethods = new HostedOptionKey<>("");

        @Option(help = "Every narrowed call also kills the VM state a safepoint may change (allocation buffer, safepoint counter). Off is unsafe; for testing only.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisKillVMState = new HostedOptionKey<>(true);

        @Option(help = "Narrowed calls also kill the JDK and VM fields their callees write. Off is unsafe; for testing only: images must break.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisKillPlatformFields = new HostedOptionKey<>(true);

        @Option(help = "Test only, deliberately unsound: claim that this method (as kills.txt names it) writes nothing. The program's output must then go wrong.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisClaimWritesNothing = new HostedOptionKey<>("");

        @Option(help = "Measurement only: count what Graal leaves in the program's methods (loads, stores, calls, control flow) and write counts.txt, control.txt, " +
                        "shape.txt, sites.txt, inlined.txt and short-names.txt. Off for builds whose time is measured: counting costs compile time.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisCountLoads = new HostedOptionKey<>(true);

        @Option(help = "Name of this configuration in the counts. Empty: derived from the other options (graal without narrowed calls, graal-ipo, " +
                        "graal-ipo-bound with KillSets=none, graal-ipo-dse with overwritten stores removed).", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisLabel = new HostedOptionKey<>("");

        @Option(help = "Which kill sets the narrowed calls get. build: worked out in the image builder from the facts the points-to analysis gives. " +
                        "none: an upper bound for a measurement, never sound: every call kills only the VM's state, no field and no array, " +
                        "so no facts are collected and no kill sets worked out; the image may be wrong and must not be run, only its counts are read.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisKillSets = new HostedOptionKey<>("build");

        @Option(help = "Also write kills.txt: each method's kill set by name, sorted, to check a build against another. Names every method, which costs time.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisWriteKillSets = new HostedOptionKey<>(false);

        @Option(help = "Measurement only: write blockers.txt (each method's kill set, why it blocks and its callees) and any-calls.txt (each call left any " +
                        "in the program's methods, with what its call-site callees or its receiver's type would leave). Changes no kill set and no compiled code. " +
                        "Needs narrowed calls with KillSets=build; names every method.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisDiagnose = new HostedOptionKey<>(false);

        @Option(help = "Measurement only, never sound: the methods whose names (as kills.txt names them) start with one of these comma-separated prefixes " +
                        "call nothing and block nothing in the kill sets, keeping their own writes, to count what a precise model of them could free. " +
                        "The image may be wrong and must not be run; only its counts are read. Needs narrowed calls with KillSets=build.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisWhatIfHarmless = new HostedOptionKey<>("");

        @Option(help = "Exception model: a call on an object no other thread can see yet (a constructor call, or a call on an object just allocated and not yet " +
                        "passed anywhere) gets a second kill set, in which locks of that object don't block, and Throwable.fillInStackTrace(int) is read with " +
                        "what is known of its stack walk. Needs narrowed calls with KillSets=build. Refused with JFR, deoptimization, runtime compilation or the interpreter.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisExceptionModel = new HostedOptionKey<>(false);

        @Option(help = "Exception model: also assume that a virtual thread's carrier is fixed while it fills in a stack trace, so the walk's volatile read of " +
                        "VirtualThread.carrierThread doesn't block. An assumption, not shown to hold. Needs -H:+SideEffectAnalysisExceptionModel.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisAssumeVirtualThreadMount = new HostedOptionKey<>(false);

        @Option(help = "Measurement only, never sound: a file of checks taken to pass, one per line: the compiled method (as kills.txt names it), the check's place " +
                        "(the inlining it came through, innermost first, as method@bci, as checks.txt names it) and its kind (NULL_POINTER, OUT_OF_BOUNDS, CLASS_CAST, ...), " +
                        "tab-separated. Right after the inliners each named check goes, with its exception path. The image is wrong wherever a named check could fail. " +
                        "Needs -H:+TrackNodeSourcePosition. A site that folds nothing stops the build.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> CheckOracleSites = new HostedOptionKey<>("");

        @Option(help = "Measurement only: write checks.txt, every explicit check (null, bounds, cast, ...) right after the inliners in the compiled methods whose names " +
                        "(as kills.txt names them) start with one of these comma-separated prefixes, with its place and kind, to name the sites of CheckOracleSites. " +
                        "Changes no code. Needs -H:+TrackNodeSourcePosition for the places.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> CheckOracleList = new HostedOptionKey<>("");
    }

    private final Path out = Path.of(Options.SideEffectAnalysisOutput.getValue());
    private final String program = Options.SideEffectAnalysisProgram.getValue();
    private final boolean narrow = Options.SideEffectAnalysisNarrowCalls.getValue();
    private final boolean overwrittenStores = Options.SideEffectAnalysisEliminateOverwrittenStores.getValue();
    private final String killSetsBy = Options.SideEffectAnalysisKillSets.getValue();
    private final boolean writeKillSets = Options.SideEffectAnalysisWriteKillSets.getValue();
    private final boolean diagnose = Options.SideEffectAnalysisDiagnose.getValue();
    private final String lie = Options.SideEffectAnalysisClaimWritesNothing.getValue();
    private final List<String> only = prefixes(Options.SideEffectAnalysisOnlyMethods.getValue());
    private final List<String> skip = prefixes(Options.SideEffectAnalysisSkipMethods.getValue());
    private final List<String> harmless = prefixes(Options.SideEffectAnalysisWhatIfHarmless.getValue());
    private final boolean exceptionModel = Options.SideEffectAnalysisExceptionModel.getValue();
    private final boolean assumeMount = Options.SideEffectAnalysisAssumeVirtualThreadMount.getValue();
    private final String label = !Options.SideEffectAnalysisLabel.getValue().isEmpty() ? Options.SideEffectAnalysisLabel.getValue()
                    : !narrow ? "graal" : killSetsBy.equals("none") ? "graal-ipo-bound" : !harmless.isEmpty() ? "graal-ipo-whatif"
                                    : exceptionModel ? "graal-ipo-exc" : overwrittenStores ? "graal-ipo-dse" : "graal-ipo";
    /** The exception model's rules and results; null when it is off. */
    private final ExceptionModel model = exceptionModel ? exceptionModelRules(assumeMount) : null;
    /** Exception model: the calls given second kill sets; null when it is off. */
    private final ApplySideEffectAnalysisPhase.UnpublishedCalls unpublishedCalls = exceptionModel ? new ApplySideEffectAnalysisPhase.UnpublishedCalls() : null;

    private final StepTimes times = new StepTimes();
    private final KillSets killSets = new KillSets(program, Options.SideEffectAnalysisKillVMState.getValue(), Options.SideEffectAnalysisKillPlatformFields.getValue());
    /** What Graal leaves in the program's methods; null when nothing is counted. */
    private final CompiledCodeCounts counts = Options.SideEffectAnalysisCountLoads.getValue() ? new CompiledCodeCounts(program) : null;
    /** The calls left any, with narrower views of their callees (measurement only); null unless diagnosed. */
    private final AnyCalls anyCalls = diagnose ? new AnyCalls(killSets) : null;
    /** The check oracle (measurement only, never sound), folding or listing checks; null when neither is asked for. */
    private final CheckOraclePhase checkOracle = Options.CheckOracleSites.getValue().isEmpty() && Options.CheckOracleList.getValue().isEmpty() ? null
                    : new CheckOraclePhase(times, Options.CheckOracleSites.getValue(), prefixes(Options.CheckOracleList.getValue()));
    /** Methods that share a name in kills.txt, for timings.txt; -1 if kills.txt was not written. */
    private int sharedNames = -1;
    private int methodsSharingNames;

    @Override
    public boolean isInConfiguration(IsInConfigurationAccess access) {
        return Options.SideEffectAnalysis.getValue();
    }

    @Override
    public void beforeAnalysis(BeforeAnalysisAccess access) {
        if (narrow) {
            checkOptions();
        }
        if (diagnose && !(narrow && killSetsBy.equals("build"))) {
            throw UserError.abort("-H:+SideEffectAnalysisDiagnose needs narrowed calls with -H:SideEffectAnalysisKillSets=build");
        }
        if (!harmless.isEmpty() && !(narrow && killSetsBy.equals("build"))) {
            throw UserError.abort("-H:SideEffectAnalysisWhatIfHarmless needs narrowed calls with -H:SideEffectAnalysisKillSets=build");
        }
        if (assumeMount && !exceptionModel) {
            throw UserError.abort("-H:+SideEffectAnalysisAssumeVirtualThreadMount needs -H:+SideEffectAnalysisExceptionModel");
        }
        if (exceptionModel) {
            checkExceptionModel();
        }
        PointsToExport.diagnoseBlockers(diagnose);
        PointsToExport.whatIfHarmless(harmless);
        PointsToExport.exceptionModel(model);
        if (model != null) {
            model.listEveryCandidate(diagnose);
        }
        if (narrow && killSetsBy.equals("build") && ((FeatureImpl.BeforeAnalysisAccessImpl) access).getBigBang() instanceof PointsToAnalysis bb) {
            PointsToExport.recordDuringAnalysis(bb);
        }
    }

    /**
     * Fails the build if the exception model's conditions don't hold. JFR: the monitor code may emit
     * events, which the call graph doesn't show. Deoptimization, runtime compilation, runtime code
     * installation, the interpreter: the stack walk then meets frames the model doesn't know, and
     * an object may be seen from a frame state.
     */
    private void checkExceptionModel() {
        if (!(narrow && killSetsBy.equals("build"))) {
            throw UserError.abort("-H:+SideEffectAnalysisExceptionModel needs narrowed calls with -H:SideEffectAnalysisKillSets=build");
        }
        if (!harmless.isEmpty()) {
            throw UserError.abort("-H:+SideEffectAnalysisExceptionModel and -H:SideEffectAnalysisWhatIfHarmless don't go together");
        }
        List<String> present = new ArrayList<>();
        if (HasJfrSupport.get()) {
            present.add("JFR");
        }
        if (DeoptimizationSupport.enabled()) {
            present.add("deoptimization");
        }
        if (RuntimeCompilation.isEnabled()) {
            present.add("runtime compilation");
        }
        if (RuntimeCodeInstallation.isEnabled()) {
            present.add("runtime code installation");
        }
        if (InterpreterSupport.isEnabled()) {
            present.add("the interpreter");
        }
        if (!present.isEmpty()) {
            throw UserError.abort("-H:+SideEffectAnalysisExceptionModel is not sound with %s in the image", String.join(", ", present));
        }
    }

    /**
     * The exception model's rules for {@code Throwable.fillInStackTrace(int)}'s reach. Each cut or
     * drop stands for something known about this reach that the call graph can't show:
     * <ul>
     * <li>The walk's visitor is the {@code BacktraceVisitor} the root allocates: the class is final,
     * and {@code StackFrameVisitor}'s methods that take a frame are final and call the visitor's
     * own.</li>
     * <li>A {@code Throwable} has a monitor slot of its own (every instantiated type has one in a
     * closed world), so the monitor code never takes the map for objects without one.</li>
     * <li>The concatenation of the walk's error message has only {@code String}s.</li>
     * <li>The fatal-error paths never return, so what they do is never seen by the caller.</li>
     * </ul>
     * The root's receiver may leave the root only for the monitor code's {@code isLockedByAnyThread}.
     * The reach may then block only in the monitor code (the monitor's state, and installing a new
     * monitor into the exception's slot, which no other thread can see) and in reading whether this
     * thread crashed, a thread-local only this thread writes. With {@code assumeMount}, also when a
     * virtual thread reads its carrier.
     */
    private static ExceptionModel exceptionModelRules(boolean assumeMount) {
        String stack = "com.oracle.svm.core.stack.";
        String monitors = "com.oracle.svm.core.monitor.";
        String backtrace = "com.oracle.svm.core.jdk.BacktraceVisitor.";
        List<ExceptionModel.Cut> cuts = List.of(
                        new ExceptionModel.Cut(stack + "JavaStackWalker.visitRegularFrame", List.of(stack + "StackFrameVisitor.visitRegularFrame")),
                        new ExceptionModel.Cut(stack + "JavaStackWalker.visitDeoptimizedFrame", List.of(stack + "StackFrameVisitor.visitDeoptimizedFrame")),
                        new ExceptionModel.Cut(stack + "JavaStackWalker.visitUnknownFrame", List.of(stack + "StackFrameVisitor.unknownFrame")),
                        new ExceptionModel.Cut(stack + "StackFrameVisitor.", List.of(backtrace, stack + "JavaStackWalker.fatalErrorUnknownFrameEncountered")),
                        new ExceptionModel.Cut(stack + "JavaStackFrameVisitor.dispatch", List.of(backtrace, stack + "JavaStackFrameVisitor.")),
                        new ExceptionModel.Cut("com.oracle.svm.core.sboutlining.concat.SubstrateStringConcatHelper.stringOf", List.of("java.lang.String.")),
                        new ExceptionModel.Cut(monitors + "MultiThreadedMonitorSupport.getOrCreateMonitor(Ljava/lang/Object;ZLcom",
                                        List.of(monitors + "MultiThreadedMonitorSupport.getOrCreateMonitorFromObject")));
        List<String> drops = List.of("com.oracle.svm.shared.util.VMError.shouldNotReachHere", "com.oracle.svm.core.jdk.VMErrorSubstitutions",
                        stack + "JavaStackWalker.fatalErrorUnknownFrameEncountered");
        List<ExceptionModel.Allowed> allowed = new ArrayList<>(List.of(
                        new ExceptionModel.Allowed(monitors + "JavaMonitor.isLocked(", "volatile " + monitors + "JavaMonitorQueuedSynchronizer.state"),
                        new ExceptionModel.Allowed(monitors + "MultiThreadedMonitorSupport.getOrCreateMonitorFromObject(", "sync UnsafeCompareAndSwapNode"),
                        new ExceptionModel.Allowed("com.oracle.svm.core.thread.VMThreads$SafepointBehavior.isCrashedThread(", "sync LoadVMThreadLocalNode")));
        if (assumeMount) {
            allowed.add(new ExceptionModel.Allowed("com.oracle.svm.core.thread.JavaThreads.visitCurrentVirtualThreadStackFrames(", "volatile java.lang.VirtualThread.carrierThread"));
        }
        // The root passes its receiver only to the monitor code, which reads the receiver's monitor and
        // installs a new one into the receiver's own slot.
        List<String> rootEscapes = List.of("call " + monitors + "MonitorSupport.isLockedByAnyThread(", "call " + monitors + "MultiThreadedMonitorSupport.isLockedByAnyThread(");
        return new ExceptionModel("java.lang.Throwable.fillInStackTrace(I)", rootEscapes, cuts, drops, allowed);
    }

    /** Fails the build on an option value it doesn't know. */
    private void checkOptions() {
        if (!List.of("build", "none").contains(killSetsBy)) {
            throw UserError.abort("-H:SideEffectAnalysisKillSets is build or none (none only with narrowed calls), not %s", killSetsBy);
        }
    }

    @Override
    public void afterAnalysis(AfterAnalysisAccess access) {
        if (!narrow) {
            return;
        }
        if (killSetsBy.equals("none")) {
            killSets.writeNothing();
            return;
        }
        FeatureImpl.AfterAnalysisAccessImpl impl = (FeatureImpl.AfterAnalysisAccessImpl) access;
        PointsToAnalysis bb = (PointsToAnalysis) impl.getBigBang();
        AnalysisUniverse universe = impl.getUniverse();
        long start = System.nanoTime();
        boolean compiled = true; // the image is compiled next, so a call without targets can never execute
        KillSetTable table = PointsToExport.killSets(bb, universe, compiled);
        PointsToExport.stopRecording(bb);
        times.time("export", start);
        PointsToExport.STEP_NANOS.forEach((step, stepNanos) -> times.add("export: " + step, stepNanos));
        killSets.read(table);
        if (writeKillSets || diagnose || !lie.isEmpty() || !only.isEmpty() || !skip.isEmpty()) {
            // Only these name methods; the kill sets themselves need no names.
            start = System.nanoTime();
            PointsToExport.nameMethods(universe);
            times.time("names", start);
        }
        if (writeKillSets) {
            start = System.nanoTime();
            KillSetTable.KillsText text = table.lines();
            try {
                Files.createDirectories(out);
                Files.write(out.resolve("kills.txt"), text.lines());
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
            sharedNames = text.sharedNames();
            methodsSharingNames = text.methodsSharingNames();
            times.time("kills.txt", start);
        }
        if (diagnose) {
            start = System.nanoTime();
            try {
                Files.createDirectories(out);
                Files.write(out.resolve("blockers.txt"), killSets.blockerLines());
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
            times.time("blockers.txt (measurement only)", start);
        }
        if (model != null && (writeKillSets || diagnose)) {
            try {
                Files.createDirectories(out);
                Files.write(out.resolve("exception-model.txt"), model.lines());
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
        }
        if (!lie.isEmpty()) {
            for (AnalysisMethod method : universe.getMethods()) {
                if (PointsToExport.methodKey(method).equals(lie)) {
                    killSets.claimWritesNothing(method);
                }
            }
        }
    }

    @Override
    public void beforeCompilation(BeforeCompilationAccess access) {
        killSets.useImage(((FeatureImpl.BeforeCompilationAccessImpl) access).getUniverse());
    }

    @Override
    public void registerGraalPhases(Providers providers, Suites suites, boolean hosted, boolean fallback) {
        if (hosted) {
            List<Phase> phases = new ArrayList<>();
            if (checkOracle != null) {
                // the check oracle first, so that the calls are narrowed in the graph it leaves
                phases.add(checkOracle);
            }
            if (narrow) {
                phases.addAll(highTierPhases());
            }
            if (!phases.isEmpty()) {
                /*
                 * Insert after Native Image's inliners (where RemoveUnwindPhase is), so that calls and stores
                 * inlining brings in are narrowed too. Before the inliners only canonicalization runs, which
                 * no kill set affects.
                 */
                ListIterator<BasePhase<? super HighTierContext>> afterInlining = suites.getHighTier().findPhase(RemoveUnwindPhase.class);
                if (afterInlining != null) {
                    phases.forEach(afterInlining::add);
                } else {
                    Collections.reverse(phases);
                    phases.forEach(suites.getHighTier()::prependPhase);
                }
            }
            if (counts != null) {
                suites.getLowTier().appendPhase(counts.newPhase(times));
            }
        }
    }

    /** The phases inserted after the inliners, in order: narrowing calls, then overwritten stores. */
    private List<Phase> highTierPhases() {
        List<Phase> phases = new ArrayList<>();
        phases.add(new ApplySideEffectAnalysisPhase(times, killSets, program, only, skip, counts, anyCalls, unpublishedCalls));
        if (overwrittenStores) {
            phases.add(new EliminateOverwrittenStoresPhase(times, program, counts));
        }
        return phases;
    }

    @Override
    public void afterCompilation(AfterCompilationAccess access) {
        try {
            Files.createDirectories(out);
            if (counts != null) {
                long start = System.nanoTime();
                counts.write(out, label);
                times.time("write counts (measurement only)", start);
            }
            if (anyCalls != null) {
                long start = System.nanoTime();
                anyCalls.write(out);
                times.time("any-calls.txt (measurement only)", start);
            }
            List<String> oracleProblems = checkOracle == null ? List.of() : checkOracle.write(out);
            Files.writeString(out.resolve("timings.txt"), timings());
            if (!oracleProblems.isEmpty()) {
                throw UserError.abort("CheckOracleSites: %s (see %s)", String.join("; ", oracleProblems), out.resolve("oracle.txt"));
            }
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    /** Contents of timings.txt: each step's cost, then notes on the kill sets. */
    private StringBuilder timings() {
        StringBuilder timings = new StringBuilder("# step\tseconds\truns (the facts and kill sets once, a phase once per graph, summed over the compiler's threads)\n");
        times.appendTo(timings);
        timings.append(String.format("# %d methods with facts%n", killSets.methodsWithFacts()));
        if (PointsToExport.unknownFields() > 0) {
            timings.append(String.format("# %d writes of a field the analysis has not: their methods kill everything%n", PointsToExport.unknownFields()));
        }
        if (sharedNames > 0) {
            timings.append(String.format("# kills.txt: %d names shared by %d methods (hidden classes with the same code), each on one line%n", sharedNames, methodsSharingNames));
        }
        if (counts != null) {
            counts.notes().forEach(note -> timings.append("# ").append(note).append('\n'));
        } else {
            timings.append(String.format("# nothing counted (-H:-SideEffectAnalysisCountLoads)%n"));
        }
        if (checkOracle != null) {
            timings.append("# ").append(checkOracle.summary()).append(checkOracle.folds() ? ": the image is wrong wherever a named check could fail" : "").append('\n');
        }
        if (narrow && killSetsBy.equals("none")) {
            timings.append(String.format("# every call kills only the VM's state: an upper bound for counting loads, not sound, the image must not be run%n"));
        }
        if (!harmless.isEmpty()) {
            timings.append(String.format("# what-if, not sound, the image must not be run: %d methods taken as harmless leaves (%s)%n", PointsToExport.harmlessLeaves(),
                            String.join(",", harmless)));
        }
        if (model != null) {
            timings.append("# ").append(model.summary()).append('\n');
            timings.append("# ").append(unpublishedCalls.summary()).append('\n');
            timings.append(String.format("# exception model assumes: no native code calls a constructor on an object that exists already (JNI)%s%n",
                            assumeMount ? "; a virtual thread's carrier is fixed while it fills in a stack trace" : ""));
        }
        return timings;
    }

    /** The entries of a comma-separated option; none for an empty one. */
    private static List<String> prefixes(String commaSeparated) {
        return Arrays.stream(commaSeparated.split(",")).filter(prefix -> !prefix.isEmpty()).toList();
    }
}
