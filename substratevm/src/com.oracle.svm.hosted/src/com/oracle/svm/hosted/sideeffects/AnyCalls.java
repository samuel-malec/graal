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
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ConcurrentLinkedQueue;
import java.util.concurrent.atomic.AtomicLong;

import com.oracle.graal.pointsto.meta.AnalysisMethod;
import com.oracle.svm.core.nodes.SubstrateMethodCallTargetNode;
import com.oracle.svm.hosted.meta.HostedMethod;
import com.oracle.svm.hosted.meta.HostedType;

import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.cfg.ControlFlowGraph;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.graal.compiler.nodes.type.StampTool;
import jdk.vm.ci.meta.JavaMethodProfile;
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.ResolvedJavaType;

/**
 * Measurement only ({@code -H:+SideEffectAnalysisDiagnose}): every call in the program's methods
 * whose kill set is {@code any}, and what two narrower views of its callees would leave. Changes
 * nothing: the kill sets and the compiled code are those of a build without it. Written to
 * {@code any-calls.txt}, one line per call:
 * <ol>
 * <li>the method the call is in, and its target, named as in {@code kills.txt};</li>
 * <li>{@code direct} or {@code virtual}, and the call's loop depth right after the inliners;</li>
 * <li>four sets of callees, each {@code n:k:indices}: how many callees, how many of them write
 * anything (kill set {@code any}, or no facts), and the blockers.txt indices of those ({@code ?}
 * for a callee without facts; at most {@value #SHOWN}, then {@code +more}). The sets are what
 * {@link KillSets#killsOf} takes (the target's implementations), the analysis' callees at this
 * call site (Native Image's static method profile; {@code ?} if there is none, as for a call with
 * more callees than {@code -H:AnalysisSizeCutoff}), the implementations the receiver's type allows
 * ({@code =} if that type is no narrower than the target's class), and the callees in both. A
 * direct call has one callee, so its last three are {@code -}.</li>
 * </ol>
 * The call's kill set would no longer be {@code any} with a set whose {@code k} is 0.
 */
final class AnyCalls {
    private static final int SHOWN = 64;

    private final KillSets killSets;
    private final ConcurrentLinkedQueue<String> lines = new ConcurrentLinkedQueue<>();
    private final AtomicLong narrowed = new AtomicLong();
    /** The instantiated types at or below a type, by type. */
    private final Map<HostedType, List<HostedType>> instantiated = new ConcurrentHashMap<>();
    /** The implementations a receiver of a type may call, by type and target. */
    private final Map<TypeAndTarget, List<AnalysisMethod>> byType = new ConcurrentHashMap<>();

    private record TypeAndTarget(HostedType type, boolean exact, HostedMethod target) {
    }

    AnyCalls(KillSets killSets) {
        this.killSets = killSets;
    }

    /** Counts a call that got a narrower kill set than {@code any}. */
    void narrowed() {
        narrowed.incrementAndGet();
    }

    /** Records a call whose kill set is {@code any}; {@code cfg} has the graph's loops. */
    void record(StructuredGraph graph, Invoke invoke, MethodCallTargetNode target, ControlFlowGraph cfg) {
        HostedMethod method = (HostedMethod) target.targetMethod();
        boolean direct = target.invokeKind().isDirect();
        List<AnalysisMethod> implementations = new ArrayList<>();
        for (HostedMethod callee : direct ? new HostedMethod[]{method} : method.getImplementations()) {
            implementations.add(callee.getWrapped());
        }
        HIRBlock block = cfg.blockFor(invoke.asFixedNode());
        String depth = block == null ? "-1" : Integer.toString(block.getLoopDepth());
        String views;
        if (direct) {
            views = "-\t-\t-"; // one callee: nothing to narrow
        } else {
            List<AnalysisMethod> site = siteCallees(target);
            List<AnalysisMethod> receiver = receiverCallees(target, method);
            List<AnalysisMethod> both = site == null ? receiver : receiver == null ? site : intersection(site, receiver);
            views = String.join("\t", described(site, "?"), described(receiver, "="), described(both, "?"));
        }
        lines.add(String.join("\t", Names.exportName(graph.method()), Names.exportName(method), direct ? "direct" : "virtual", depth,
                        described(implementations, "?"), views));
    }

    /** The analysis' callees at this call site, from Native Image's static method profile; null if there is none or it is incomplete. */
    private static List<AnalysisMethod> siteCallees(MethodCallTargetNode target) {
        if (!(target instanceof SubstrateMethodCallTargetNode substrate)) {
            return null;
        }
        JavaMethodProfile profile = substrate.getStaticMethodProfile();
        if (profile == null || profile.getNotRecordedProbability() != 0.0) {
            return null;
        }
        List<AnalysisMethod> callees = new ArrayList<>();
        for (JavaMethodProfile.ProfiledMethod profiled : profile.getMethods()) {
            ResolvedJavaMethod callee = profiled.getMethod();
            if (callee instanceof HostedMethod hosted) {
                callees.add(hosted.getWrapped());
            } else if (callee instanceof AnalysisMethod analysed) {
                callees.add(analysed);
            } else {
                return null;
            }
        }
        return callees;
    }

    /**
     * The implementations a receiver of its stamp's type may call: the target resolved in every
     * instantiated type at or below it (only in that type if the stamp is exact). Null if the type
     * is no narrower than the target's class.
     */
    private List<AnalysisMethod> receiverCallees(MethodCallTargetNode target, HostedMethod method) {
        if (target.arguments().isEmpty()) {
            return null;
        }
        ResolvedJavaType type = StampTool.typeOrNull(target.receiver());
        HostedType declaring = method.getDeclaringClass();
        if (!(type instanceof HostedType stampType) || stampType.equals(declaring) || stampType.isAssignableFrom(declaring) || !declaring.isAssignableFrom(stampType)) {
            return null;
        }
        boolean exact = StampTool.isExactType(target.receiver());
        return byType.computeIfAbsent(new TypeAndTarget(stampType, exact, method), key -> {
            Set<AnalysisMethod> found = new LinkedHashSet<>();
            for (HostedType receiverType : key.exact() ? List.of(key.type()) : instantiatedAtOrBelow(key.type())) {
                if (receiverType.isInstantiated() && receiverType.resolveConcreteMethod(key.target(), receiverType) instanceof HostedMethod resolved) {
                    found.add(resolved.getWrapped());
                }
            }
            return List.copyOf(found);
        });
    }

    /** The instantiated types at or below {@code type}, through Native Image's subtype graph. */
    private List<HostedType> instantiatedAtOrBelow(HostedType type) {
        return instantiated.computeIfAbsent(type, start -> {
            List<HostedType> found = new ArrayList<>();
            Set<HostedType> seen = new HashSet<>();
            ArrayDeque<HostedType> work = new ArrayDeque<>(List.of(start));
            while (!work.isEmpty()) {
                HostedType t = work.pop();
                if (seen.add(t)) {
                    if (t.isInstantiated()) {
                        found.add(t);
                    }
                    Collections.addAll(work, t.getSubTypes());
                }
            }
            return found;
        });
    }

    private static List<AnalysisMethod> intersection(List<AnalysisMethod> a, List<AnalysisMethod> b) {
        Set<AnalysisMethod> inB = new HashSet<>(b);
        return a.stream().filter(inB::contains).toList();
    }

    /** {@code n:k:indices} for a set of callees, or {@code missing} for none. */
    private String described(List<AnalysisMethod> callees, String missing) {
        if (callees == null) {
            return missing;
        }
        StringBuilder anyOnes = new StringBuilder();
        int any = 0;
        for (AnalysisMethod callee : callees) {
            if (killSets.writesAnything(callee)) {
                if (any < SHOWN) {
                    int index = killSets.indexOf(callee);
                    anyOnes.append(any == 0 ? "" : ",").append(index < 0 ? "?" : Integer.toString(index));
                } else if (any == SHOWN) {
                    anyOnes.append(",+more");
                }
                any++;
            }
        }
        return callees.size() + ":" + any + ":" + anyOnes;
    }

    /** Writes any-calls.txt, sorted, with a header that counts the calls. */
    void write(Path out) throws IOException {
        List<String> sorted = new ArrayList<>(lines);
        Collections.sort(sorted);
        List<String> file = new ArrayList<>(sorted.size() + 2);
        file.add(String.format("# %d calls in the program's methods narrowed, %d left any (listed); measurement only, nothing changed", narrowed.get(), sorted.size()));
        file.add("# method\ttarget\tdirect or virtual\tloop depth\timplementations\tcall-site callees\treceiver type\tboth (each n:k:indices of the k that write anything)");
        file.addAll(sorted);
        Files.write(out.resolve("any-calls.txt"), file);
    }
}
