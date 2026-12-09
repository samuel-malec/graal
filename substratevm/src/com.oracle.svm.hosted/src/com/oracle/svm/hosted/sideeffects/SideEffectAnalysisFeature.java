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
import com.oracle.graal.pointsto.export.KillSetTable;
import com.oracle.graal.pointsto.export.PointsToExport;
import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.graal.pointsto.meta.AnalysisUniverse;
import com.oracle.svm.core.feature.InternalFeature;
import com.oracle.svm.core.graal.phases.RemoveUnwindPhase;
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
 * thread with another, so a method that has one, or calls one that has, writes {@code any}.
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
    private final String label = !Options.SideEffectAnalysisLabel.getValue().isEmpty() ? Options.SideEffectAnalysisLabel.getValue()
                    : !narrow ? "graal" : killSetsBy.equals("none") ? "graal-ipo-bound" : !harmless.isEmpty() ? "graal-ipo-whatif"
                                    : overwrittenStores ? "graal-ipo-dse" : "graal-ipo";

    private final StepTimes times = new StepTimes();
    private final KillSets killSets = new KillSets(program, Options.SideEffectAnalysisKillVMState.getValue(), Options.SideEffectAnalysisKillPlatformFields.getValue());
    /** What Graal leaves in the program's methods; null when nothing is counted. */
    private final CompiledCodeCounts counts = Options.SideEffectAnalysisCountLoads.getValue() ? new CompiledCodeCounts(program) : null;
    /** The calls left any, with narrower views of their callees (measurement only); null unless diagnosed. */
    private final AnyCalls anyCalls = diagnose ? new AnyCalls(killSets) : null;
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
        PointsToExport.diagnoseBlockers(diagnose);
        PointsToExport.whatIfHarmless(harmless);
        if (narrow && killSetsBy.equals("build") && ((FeatureImpl.BeforeAnalysisAccessImpl) access).getBigBang() instanceof PointsToAnalysis bb) {
            PointsToExport.recordDuringAnalysis(bb);
        }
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
            if (narrow) {
                /*
                 * Insert after Native Image's inliners (where RemoveUnwindPhase is), so that calls and stores
                 * inlining brings in are narrowed too. Before the inliners only canonicalization runs, which
                 * no kill set affects.
                 */
                List<Phase> phases = highTierPhases();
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
        phases.add(new ApplySideEffectAnalysisPhase(times, killSets, program, only, skip, counts, anyCalls));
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
            Files.writeString(out.resolve("timings.txt"), timings());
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
        if (narrow && killSetsBy.equals("none")) {
            timings.append(String.format("# every call kills only the VM's state: an upper bound for counting loads, not sound, the image must not be run%n"));
        }
        if (!harmless.isEmpty()) {
            timings.append(String.format("# what-if, not sound, the image must not be run: %d methods taken as harmless leaves (%s)%n", PointsToExport.harmlessLeaves(),
                            String.join(",", harmless)));
        }
        return timings;
    }

    /** The entries of a comma-separated option; none for an empty one. */
    private static List<String> prefixes(String commaSeparated) {
        return Arrays.stream(commaSeparated.split(",")).filter(prefix -> !prefix.isEmpty()).toList();
    }
}
