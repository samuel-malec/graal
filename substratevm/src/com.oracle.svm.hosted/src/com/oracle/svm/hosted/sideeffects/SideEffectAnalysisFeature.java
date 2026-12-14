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

import java.util.ArrayList;
import java.util.List;
import java.util.ListIterator;
import java.util.function.Predicate;

import com.oracle.graal.pointsto.PointsToAnalysis;
import com.oracle.graal.pointsto.reports.ReportUtils;
import com.oracle.graal.pointsto.sideeffects.KillSetTable;
import com.oracle.graal.pointsto.sideeffects.SideEffectSummaries;
import com.oracle.graal.pointsto.sideeffects.StackTraceRules;
import com.oracle.svm.core.SubstrateOptions;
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

import jdk.graal.compiler.debug.MethodFilter;
import jdk.graal.compiler.options.Option;
import jdk.graal.compiler.options.OptionStability;
import jdk.graal.compiler.phases.BasePhase;
import jdk.graal.compiler.phases.tiers.HighTierContext;
import jdk.graal.compiler.phases.tiers.Suites;
import jdk.graal.compiler.phases.util.Providers;
import jdk.vm.ci.meta.ResolvedJavaMethod;

/**
 * Restricts the memory that calls may write, so that Graal's memory optimizations (read
 * elimination, floating reads, loop-invariant code motion) work across calls they cannot see into.
 * <p>
 * By default, a call kills all memory. Using the closed-world points-to analysis, this feature
 * computes for each method the memory a call to it may write, including through its callees: its
 * kill set ({@link SideEffectSummaries}). After Native Image's inliners, each call in the selected
 * methods gets the union of the kill sets of its possible targets
 * ({@link ApplySideEffectAnalysisPhase}). Graal's existing phases then perform the optimizations.
 * <p>
 * A method whose code may synchronize with another thread (a monitor operation, a volatile access, a
 * fence, or an atomic read-modify-write) may make writes of other threads visible, so its kill set
 * is all of memory, as is the kill set of every method that may call it. With
 * {@code -H:+SideEffectAnalysisUnpublishedReceivers}, a monitor operation on an object that no other
 * thread can reference yet does not count, which in particular gives the construction of exceptions
 * a narrower kill set.
 * <p>
 * Every narrowed call also kills the VM state that a safepoint in a callee may change, as Native
 * Image's own safepoints do, in particular the allocation buffer, which a garbage collection resets.
 * Allocations are lowered after the memory graph is built, so without this kill an allocation after
 * the call could use a buffer pointer read before it. No call kills init memory: a callee
 * initializes and publishes what it allocates before it returns ({@code PublishWritesNode}).
 */
@AutomaticallyRegisteredFeature
public final class SideEffectAnalysisFeature implements InternalFeature {

    public static final class Options {
        @Option(help = "Restrict the memory each call may write to what its possible callees write, as computed with the points-to analysis.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysis = new HostedOptionKey<>(false);

        @Option(help = "Comma-separated class name prefixes of the methods in which calls are restricted. Empty: all classes outside the JDK and GraalVM. *: all classes.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisClasses = new HostedOptionKey<>("");

        @Option(help = "Only restrict calls in the methods that match this method filter. For debugging.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<String> SideEffectAnalysisMethodFilter = new HostedOptionKey<>("");

        @Option(help = "Give calls whose receiver no other thread can reference yet (constructor calls, and calls on an object that was just allocated) a separate kill set " +
                        "in which monitor operations on that receiver do not synchronize. This applies in particular to the construction of exceptions. " +
                        "Not supported with JFR, deoptimization, runtime compilation, or the interpreter.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisUnpublishedReceivers = new HostedOptionKey<>(false);

        @Option(help = "Assume that the carrier of a virtual thread does not change while the virtual thread fills in a stack trace, so that the volatile read of " +
                        "VirtualThread.carrierThread in the stack walk does not synchronize. Requires -H:+SideEffectAnalysisUnpublishedReceivers.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisAssumeFixedCarrierThread = new HostedOptionKey<>(false);

        @Option(help = "Print the kill set of every summarized method to a file in the reports directory.", //
                        stability = OptionStability.EXPERIMENTAL)//
        public static final HostedOptionKey<Boolean> SideEffectAnalysisPrintKillSets = new HostedOptionKey<>(false);
    }

    private final boolean unpublishedReceivers = Options.SideEffectAnalysisUnpublishedReceivers.getValue();
    private final KillSets killSets = new KillSets();
    private SideEffectSummaries summaries;

    @Override
    public boolean isInConfiguration(IsInConfigurationAccess access) {
        return Options.SideEffectAnalysis.getValue();
    }

    @Override
    public void beforeAnalysis(BeforeAnalysisAccess access) {
        if (Options.SideEffectAnalysisAssumeFixedCarrierThread.getValue() && !unpublishedReceivers) {
            throw UserError.abort("-H:+SideEffectAnalysisAssumeFixedCarrierThread requires -H:+SideEffectAnalysisUnpublishedReceivers");
        }
        if (unpublishedReceivers) {
            checkUnpublishedReceiversSupported();
        }
        if (!(((FeatureImpl.BeforeAnalysisAccessImpl) access).getBigBang() instanceof PointsToAnalysis bb)) {
            throw UserError.abort("-H:+SideEffectAnalysis requires the points-to analysis");
        }
        summaries = new SideEffectSummaries(unpublishedReceivers ? stackTraceRules(Options.SideEffectAnalysisAssumeFixedCarrierThread.getValue()) : null);
        summaries.recordDuringAnalysis(bb);
    }

    /**
     * Fails the build if the image contains code that the rules for unpublished receivers do not
     * cover. JFR: the monitor code may emit events that the call graph does not show.
     * Deoptimization, runtime compilation, runtime code installation and the interpreter: the stack
     * walk then visits frames the rules do not describe, and an object may be referenced from a
     * frame state.
     */
    private static void checkUnpublishedReceiversSupported() {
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
            throw UserError.abort("-H:+SideEffectAnalysisUnpublishedReceivers is not supported with %s in the image", String.join(", ", present));
        }
    }

    /**
     * The rules for the code reachable from {@code Throwable.fillInStackTrace(int)}. Each rule states
     * a fact about this code that the call graph does not show:
     * <ul>
     * <li>The stack walk's visitor is the {@code BacktraceVisitor} allocated by the method. Its class
     * is final, and the methods of {@code StackFrameVisitor} that take a frame are final and call the
     * visitor's own methods.</li>
     * <li>Every instantiated type has its own monitor slot in a closed world, so the monitor code
     * never uses the monitor map for a {@code Throwable}.</li>
     * <li>The error message built during the stack walk only concatenates {@code String}s.</li>
     * <li>The fatal error paths never return, so their effects are never visible to the caller.</li>
     * </ul>
     * The receiver of {@code fillInStackTrace(int)} may only be passed to the monitor code's
     * {@code isLockedByAnyThread}. The only allowed synchronizing effects are those of the monitor
     * code (on the receiver's own monitor, which no other thread can reference), and the read of
     * whether the current thread crashed (a thread-local that only the current thread writes). If
     * {@code assumeFixedCarrierThread}, a virtual thread's read of its carrier is allowed as well.
     */
    private static StackTraceRules stackTraceRules(boolean assumeFixedCarrierThread) {
        String stack = "com.oracle.svm.core.stack.";
        String monitors = "com.oracle.svm.core.monitor.";
        String backtrace = "com.oracle.svm.core.jdk.BacktraceVisitor.";
        List<StackTraceRules.Cut> cuts = List.of(
                        new StackTraceRules.Cut(stack + "JavaStackWalker.visitRegularFrame", List.of(stack + "StackFrameVisitor.visitRegularFrame")),
                        new StackTraceRules.Cut(stack + "JavaStackWalker.visitDeoptimizedFrame", List.of(stack + "StackFrameVisitor.visitDeoptimizedFrame")),
                        new StackTraceRules.Cut(stack + "JavaStackWalker.visitUnknownFrame", List.of(stack + "StackFrameVisitor.unknownFrame")),
                        new StackTraceRules.Cut(stack + "StackFrameVisitor.", List.of(backtrace, stack + "JavaStackWalker.fatalErrorUnknownFrameEncountered")),
                        new StackTraceRules.Cut(stack + "JavaStackFrameVisitor.dispatch", List.of(backtrace, stack + "JavaStackFrameVisitor.")),
                        new StackTraceRules.Cut("com.oracle.svm.core.sboutlining.concat.SubstrateStringConcatHelper.stringOf", List.of("java.lang.String.")),
                        new StackTraceRules.Cut(monitors + "MultiThreadedMonitorSupport.getOrCreateMonitor(Ljava/lang/Object;ZLcom",
                                        List.of(monitors + "MultiThreadedMonitorSupport.getOrCreateMonitorFromObject")));
        List<String> ignoredCallees = List.of("com.oracle.svm.shared.util.VMError.shouldNotReachHere", "com.oracle.svm.core.jdk.VMErrorSubstitutions",
                        stack + "JavaStackWalker.fatalErrorUnknownFrameEncountered");
        List<StackTraceRules.AllowedEffect> allowedEffects = new ArrayList<>(List.of(
                        new StackTraceRules.AllowedEffect(monitors + "JavaMonitor.isLocked(", "volatile " + monitors + "JavaMonitorQueuedSynchronizer.state"),
                        new StackTraceRules.AllowedEffect(monitors + "MultiThreadedMonitorSupport.getOrCreateMonitorFromObject(", "sync UnsafeCompareAndSwapNode"),
                        new StackTraceRules.AllowedEffect("com.oracle.svm.core.thread.VMThreads$SafepointBehavior.isCrashedThread(", "sync LoadVMThreadLocalNode")));
        if (assumeFixedCarrierThread) {
            allowedEffects.add(new StackTraceRules.AllowedEffect("com.oracle.svm.core.thread.JavaThreads.visitCurrentVirtualThreadStackFrames(",
                            "volatile java.lang.VirtualThread.carrierThread"));
        }
        List<String> receiverUses = List.of("call " + monitors + "MonitorSupport.isLockedByAnyThread(", "call " + monitors + "MultiThreadedMonitorSupport.isLockedByAnyThread(");
        return new StackTraceRules("java.lang.Throwable.fillInStackTrace(I)", receiverUses, cuts, ignoredCallees, allowedEffects);
    }

    @Override
    public void afterAnalysis(AfterAnalysisAccess access) {
        FeatureImpl.AfterAnalysisAccessImpl impl = (FeatureImpl.AfterAnalysisAccessImpl) access;
        PointsToAnalysis bb = (PointsToAnalysis) impl.getBigBang();
        KillSetTable table = summaries.computeKillSets(bb, impl.getUniverse());
        summaries.stopRecording(bb);
        killSets.setTable(table);
        if (Options.SideEffectAnalysisPrintKillSets.getValue()) {
            ReportUtils.report("side-effect analysis kill sets", SubstrateOptions.reportsPath(), "kill_sets", "txt", table::print);
        }
    }

    @Override
    public void beforeCompilation(BeforeCompilationAccess access) {
        killSets.useImage(((FeatureImpl.BeforeCompilationAccessImpl) access).getUniverse());
    }

    @Override
    public void registerGraalPhases(Providers providers, Suites suites, boolean hosted, boolean fallback) {
        if (!hosted) {
            return;
        }
        ApplySideEffectAnalysisPhase phase = new ApplySideEffectAnalysisPhase(killSets, narrowedMethods(), unpublishedReceivers);
        /*
         * Insert after Native Image's inliners (where RemoveUnwindPhase is), so that calls brought in
         * by inlining are restricted too. Before the inliners only canonicalization runs, which does not
         * depend on kill sets.
         */
        ListIterator<BasePhase<? super HighTierContext>> afterInlining = suites.getHighTier().findPhase(RemoveUnwindPhase.class);
        if (afterInlining != null) {
            afterInlining.add(phase);
        } else {
            suites.getHighTier().prependPhase(phase);
        }
    }

    /** The methods in which calls are restricted, as selected by the options. */
    private static Predicate<ResolvedJavaMethod> narrowedMethods() {
        String classes = Options.SideEffectAnalysisClasses.getValue();
        String filter = Options.SideEffectAnalysisMethodFilter.getValue();
        MethodFilter methodFilter = filter.isEmpty() ? MethodFilter.matchAll() : MethodFilter.parse(filter);
        return method -> SideEffectSummaries.isApplicationClass(method.getDeclaringClass().toJavaName(true), classes) && methodFilter.matches(method);
    }
}
