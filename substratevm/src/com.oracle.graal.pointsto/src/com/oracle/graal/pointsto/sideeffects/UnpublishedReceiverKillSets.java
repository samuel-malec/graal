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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import com.oracle.graal.pointsto.meta.AnalysisMethod;

/**
 * Adds second kill sets for calls whose receiver no other thread can reference yet.
 * <p>
 * A monitor operation on an object that no other thread can reference does not order the current
 * thread with any other thread, so it does not force a kill set of {@code any}. This applies in
 * particular to the construction of an exception: its constructor calls
 * {@code fillInStackTrace()}, which locks the new exception. For each method {@code m} that keeps
 * its receiver unpublished, a second node {@code m'} is added to the call graph of
 * {@link KillSetComputation}. A call to {@code m} whose receiver no other thread can reference uses
 * the kill set of {@code m'}.
 * <p>
 * A method keeps its receiver unpublished if the receiver does not escape the method
 * ({@link ObjectUses}), the only effects of the method that force a kill set of {@code any} are
 * monitor operations on the receiver, all its callees have summaries, and every method it calls on
 * its receiver also keeps the receiver unpublished. The candidates are the constructors, the
 * method of {@link StackTraceRules}, and all methods they transitively call on their receiver.
 * Starting from all candidates, methods that violate a condition are removed until no more
 * changes occur. The resulting largest set is sound for recursion through the receiver, by
 * induction on the depth of the calls.
 * <p>
 * The node {@code m'} does not force {@code any} by itself, writes what {@code m} writes, and calls
 * the second nodes of the methods {@code m} calls on its receiver and the regular nodes of its
 * other callees. A constructor is always called on a new object, because the verifier allows no
 * other use of an uninitialized object. Therefore, in every node, a call edge to a constructor that
 * has a second node goes to that node.
 * <p>
 * The method that fills in a stack trace passes its receiver to the monitor code, so the conditions
 * above reject it. Its second node instead writes everything written by the methods reachable from
 * it under {@link StackTraceRules}, and calls the second nodes of the constructors that are
 * reached. If the reachable code has an effect the rules do not allow, the method gets no second
 * node, and the candidates are computed again without it.
 * <p>
 * The remaining steps of {@link KillSetComputation} then run on the extended call graph, so a second
 * node that can reach a node that forces {@code any} still gets {@code any}.
 */
final class UnpublishedReceiverKillSets {

    private static final int[] NONE = new int[0];

    private UnpublishedReceiverKillSets() {
    }

    /**
     * The call graph extended with the second nodes: the regular nodes first, then the second
     * nodes. {@code unpublishedNode[m]} is the second node of method {@code m}, or -1.
     */
    record Graph(AnalysisMethod[] methods, int[][] callees, boolean[] killsAny, BitSet[] writes, int[] unpublishedNode, Result result) {
    }

    /** Statistics about the second kill sets, printed with the kill sets. */
    record Result(int methods, int constructors, int constructorsWithKillSet, String stackTraceMethod, int reached, int constructorsReached, String failure) {
        @Override
        public String toString() {
            String verdict = failure == null ? String.format("passed, %d methods reached, %d constructors reached", reached, constructorsReached) : "failed (" + failure + ")";
            return String.format("unpublished receivers: %d methods with a second kill set (%d of %d constructors); %s: %s", methods, constructorsWithKillSet, constructors,
                            stackTraceMethod, verdict);
        }
    }

    static Graph add(MethodSummary[] summaries, AnalysisMethod[] methods, Map<AnalysisMethod, Integer> index, int[][] callees, boolean[] killsAny, BitSet[] writes, StackTraceRules rules) {
        int n = summaries.length;
        int[][] receiverCallees = new int[n][];
        int[][] otherCallees = new int[n][];
        boolean[] calleesSummarized = new boolean[n];
        String rootName = rules.methodName();
        int root = -1;
        int constructors = 0;
        for (int m = 0; m < n; m++) {
            MethodSummary summary = summaries[m];
            if (summary.tracksReceiver()) {
                receiverCallees[m] = KillSetComputation.summarized(summary.receiverCallees, index);
                otherCallees[m] = KillSetComputation.summarized(summary.otherCallees, index);
            } else {
                receiverCallees[m] = NONE;
                otherCallees[m] = callees[m];
            }
            calleesSummarized[m] = callees[m].length == summary.callees.size();
            if (methods[m].isConstructor()) {
                constructors++;
            }
            if (root < 0 && methods[m].getName().equals(rootName) && SideEffectSummaries.methodKey(methods[m]).startsWith(rules.method)) {
                root = m;
            }
        }

        // The candidates: the constructors, the root, and all methods they call on their receiver.
        boolean[] candidate = new boolean[n];
        ArrayDeque<Integer> work = new ArrayDeque<>();
        for (int m = 0; m < n; m++) {
            if (methods[m].isConstructor() || m == root) {
                candidate[m] = true;
                work.add(m);
            }
        }
        while (!work.isEmpty()) {
            for (int c : receiverCallees[work.poll()]) {
                if (!candidate[c]) {
                    candidate[c] = true;
                    work.add(c);
                }
            }
        }

        // The conditions each candidate must meet by itself. The root is checked separately below.
        boolean[] keeps = new boolean[n];
        for (int m = 0; m < n; m++) {
            if (candidate[m]) {
                MethodSummary summary = summaries[m];
                keeps[m] = m == root ||
                                (summary.hasGraph && summary.tracksReceiver() && !summary.receiverEscapes && !summary.killsAnyOtherwise && calleesSummarized[m]);
            }
        }
        int[][] receiverCallers = KillSetComputation.callers(receiverCallees);
        removeCallersOfRemoved(candidate, keeps, receiverCallers, root);

        Reach reach = null;
        String failure = null;
        if (root >= 0) {
            reach = reach(root, summaries, methods, index, writes, keeps, rules);
            if (!reach.failures.isEmpty()) {
                failure = reach.failures.get(0) + (reach.failures.size() > 1 ? String.format(", and %d more", reach.failures.size() - 1) : "");
                keeps[root] = false;
                removeCallersOfRemoved(candidate, keeps, receiverCallers, -1);
            }
        } else {
            failure = "the method is not reachable";
        }

        int[] unpublishedNode = new int[n];
        Arrays.fill(unpublishedNode, -1);
        int added = 0;
        int constructorsWithKillSet = 0;
        for (int m = 0; m < n; m++) {
            if (keeps[m]) {
                unpublishedNode[m] = n + added++;
                if (methods[m].isConstructor()) {
                    constructorsWithKillSet++;
                }
            }
        }
        int total = n + added;
        AnalysisMethod[] allMethods = Arrays.copyOf(methods, total);
        int[][] allCallees = new int[total][];
        boolean[] allKillsAny = Arrays.copyOf(killsAny, total);
        BitSet[] allWrites = Arrays.copyOf(writes, total);
        for (int m = 0; m < n; m++) {
            allCallees[m] = toUnpublishedConstructors(callees[m], methods, keeps, unpublishedNode);
        }
        for (int m = 0; m < n; m++) {
            int node = unpublishedNode[m];
            if (node < 0) {
                continue;
            }
            allMethods[node] = methods[m];
            if (m == root) {
                allCallees[node] = reach.constructors.stream().mapToInt(c -> unpublishedNode[c]).toArray();
                allWrites[node] = reach.writes;
            } else {
                int[] other = toUnpublishedConstructors(otherCallees[m], methods, keeps, unpublishedNode);
                int[] onReceiver = Arrays.stream(receiverCallees[m]).map(c -> unpublishedNode[c]).toArray();
                assert Arrays.stream(onReceiver).allMatch(c -> c >= 0) : "a method that keeps its receiver unpublished calls one that does not on its receiver";
                allCallees[node] = concat(other, onReceiver);
                allWrites[node] = (BitSet) writes[m].clone();
            }
        }
        Result result = new Result(added, constructors, constructorsWithKillSet, rules.method, reach == null ? 0 : reach.reached.size(),
                        reach == null ? 0 : reach.constructors.size(), failure);
        return new Graph(allMethods, allCallees, allKillsAny, allWrites, unpublishedNode, result);
    }

    /**
     * Removes every candidate that calls on its receiver a method that does not keep the receiver
     * unpublished, until no more changes occur. The root is left to its own check.
     */
    private static void removeCallersOfRemoved(boolean[] candidate, boolean[] keeps, int[][] receiverCallers, int root) {
        ArrayDeque<Integer> work = new ArrayDeque<>();
        for (int m = 0; m < keeps.length; m++) {
            if (candidate[m] && !keeps[m]) {
                work.add(m);
            }
        }
        while (!work.isEmpty()) {
            int c = work.poll();
            for (int m : receiverCallers[c]) {
                if (keeps[m] && m != root) {
                    keeps[m] = false;
                    work.add(m);
                }
            }
        }
    }

    /** What the code reachable from the root under the rules does. */
    private static final class Reach {
        final List<Integer> reached = new ArrayList<>();
        /** The constructors with a second node that the reachable code calls. */
        final Set<Integer> constructors = new LinkedHashSet<>();
        final BitSet writes = new BitSet();
        final List<String> failures = new ArrayList<>();
    }

    /**
     * Follows the callees of the root under the rules, with the root's receiver unpublished, so that
     * the root's monitor operations on its receiver are allowed. Constructors with a second node are
     * not followed; the root's second node calls them instead. Every other reached method is followed
     * as if called on any object, and may only have the effects the rules allow. Only each method's
     * own writes are collected; the writes of its callees are those of the reached methods.
     */
    private static Reach reach(int root, MethodSummary[] summaries, AnalysisMethod[] methods, Map<AnalysisMethod, Integer> index, BitSet[] writes, boolean[] keeps,
                    StackTraceRules rules) {
        Reach reach = new Reach();
        boolean[] visited = new boolean[summaries.length];
        ArrayDeque<Integer> work = new ArrayDeque<>();
        visit(root, true, summaries, methods, index, writes, keeps, rules, reach, visited, work);
        while (!work.isEmpty()) {
            visit(work.poll(), false, summaries, methods, index, writes, keeps, rules, reach, visited, work);
        }
        return reach;
    }

    private static void visit(int m, boolean isRoot, MethodSummary[] summaries, AnalysisMethod[] methods, Map<AnalysisMethod, Integer> index, BitSet[] writes, boolean[] keeps,
                    StackTraceRules rules, Reach reach, boolean[] visited, ArrayDeque<Integer> work) {
        MethodSummary summary = summaries[m];
        String key = SideEffectSummaries.methodKey(methods[m]);
        reach.reached.add(m);
        reach.writes.or(writes[m]);
        if (!summary.hasGraph) {
            reach.failures.add(key + ": no graph");
        }
        if (isRoot && summary.receiverEscapes) {
            // The root's monitor operations on its receiver are allowed only if the receiver goes nowhere else.
            for (String kind : summary.receiverEscapeKinds) {
                if (rules.receiverUses.stream().noneMatch(kind::startsWith)) {
                    reach.failures.add(key + ": the receiver escapes: " + kind);
                }
            }
        }
        if (summary.killsAny) {
            if (summary.killsAnyReasons == null) {
                reach.failures.add(key + ": kills any for an unknown reason");
            } else {
                for (String reason : summary.killsAnyReasons) {
                    if (isRoot && reason.startsWith("sync-this ")) {
                        continue;
                    }
                    if (rules.allowedEffects.stream().noneMatch(a -> key.startsWith(a.method()) && reason.startsWith(a.effect()))) {
                        reach.failures.add(key + ": " + reason);
                    }
                }
            }
        }
        List<String> onlyCallees = null;
        for (StackTraceRules.Cut cut : rules.cuts) {
            if (key.startsWith(cut.caller())) {
                onlyCallees = onlyCallees == null ? new ArrayList<>() : onlyCallees;
                onlyCallees.addAll(cut.callees());
            }
        }
        for (AnalysisMethod callee : summary.callees) {
            String calleeKey = SideEffectSummaries.methodKey(callee);
            if (rules.ignoredCallees.stream().anyMatch(calleeKey::startsWith)) {
                continue;
            }
            if (onlyCallees != null && onlyCallees.stream().noneMatch(calleeKey::startsWith)) {
                continue;
            }
            Integer c = index.get(callee);
            if (c == null) {
                reach.failures.add(key + ": calls " + calleeKey + ", which has no summary");
            } else if (methods[c].isConstructor() && keeps[c]) {
                reach.constructors.add(c);
            } else if (!visited[c]) {
                // The root reached again is visited as a call on any object, so its lock then counts.
                visited[c] = true;
                work.add(c);
            }
        }
    }

    /** {@code called}, with each constructor that has a second node replaced by that node. */
    private static int[] toUnpublishedConstructors(int[] called, AnalysisMethod[] methods, boolean[] keeps, int[] unpublishedNode) {
        int[] result = called.clone();
        for (int i = 0; i < result.length; i++) {
            int c = result[i];
            if (keeps[c] && methods[c].isConstructor()) {
                result[i] = unpublishedNode[c];
            }
        }
        return result;
    }

    private static int[] concat(int[] a, int[] b) {
        int[] both = Arrays.copyOf(a, a.length + b.length);
        System.arraycopy(b, 0, both, a.length, b.length);
        return both;
    }
}
