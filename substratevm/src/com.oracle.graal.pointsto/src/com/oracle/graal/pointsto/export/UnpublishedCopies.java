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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;

import com.oracle.graal.pointsto.meta.AnalysisMethod;

/**
 * Exception model ({@link ExceptionModel}): adds to the call graph of {@link KillSetComputation} a
 * second node {@code m'} for each method {@code m} that keeps its receiver unpublished, the kill set
 * of a call to {@code m} on an object no other thread can see yet.
 * <p>
 * A method keeps its receiver unpublished ({@code ok}) if its receiver doesn't escape it, its only
 * blockers are locks of its receiver, all its callees have facts, and every method it calls on its
 * receiver keeps it unpublished too. The candidates are the constructors, the methods they call on
 * their receivers (transitively), and the model's root. Starting from all candidates, a method that
 * breaks a condition is removed until nothing changes: the largest set that satisfies them, which
 * is sound for recursion through the receiver by induction on the depth of the calls.
 * <p>
 * {@code m'} blocks nothing itself, writes what {@code m} writes itself, and calls the copies of
 * what {@code m} calls on its receiver and the normal nodes of its other callees. Every call to a
 * constructor is on a new object (the verifier allows no other use of an uninitialized one), so in
 * every node an edge to a constructor with a copy goes to the copy.
 * <p>
 * The root ({@code fillInStackTrace(int)}) passes its receiver to the monitor code, so the rule
 * above can't take it. Its copy writes everything in the root's restricted reach (the model's cuts
 * and drops), and calls the copies of the constructors that reach meets. The reach may block only
 * as the model allows; otherwise the root has no copy, and the fixpoint runs again without it.
 * <p>
 * The existing steps then run unchanged on the larger graph: a copy that reaches a blocked node is
 * {@code any}.
 */
final class UnpublishedCopies {

    private static final int[] NONE = new int[0];

    private UnpublishedCopies() {
    }

    /** The call graph with the copies: normal nodes first, then the copies; {@code copyOf[m]} is m's copy, or -1. */
    record Graph(AnalysisMethod[] methods, int[][] callees, boolean[] blocked, BitSet[] writes, String[][] blockers, int[] copyOf) {
    }

    static Graph add(PointsToExport.Facts[] known, AnalysisMethod[] methods, Map<AnalysisMethod, Integer> index, int[][] callees, boolean[] blocked, BitSet[] writes, String[][] blockers,
                    ExceptionModel model, boolean detail) {
        int n = known.length;
        int[][] thisCallees = new int[n][];
        int[][] otherCallees = new int[n][];
        boolean[] calleesKnown = new boolean[n];
        String rootName = model.rootSimpleName();
        int root = -1;
        int constructors = 0;
        for (int m = 0; m < n; m++) {
            PointsToExport.Facts f = known[m];
            if (f.thisKeys == null) {
                thisCallees[m] = NONE;
                otherCallees[m] = callees[m];
            } else {
                thisCallees[m] = withFacts(f.thisCallees, index);
                otherCallees[m] = withFacts(f.otherCallees, index);
            }
            calleesKnown[m] = callees[m].length == f.callees.size();
            if (methods[m].isConstructor()) {
                constructors++;
            }
            if (root < 0 && methods[m].getName().equals(rootName) && StableNames.methodKey(methods[m]).startsWith(model.root)) {
                root = m;
            }
        }

        // The candidates: constructors, the root, and what they call on their receivers.
        boolean[] candidate = new boolean[n];
        ArrayDeque<Integer> work = new ArrayDeque<>();
        for (int m = 0; m < n; m++) {
            if (methods[m].isConstructor() || m == root) {
                candidate[m] = true;
                work.add(m);
            }
        }
        while (!work.isEmpty()) {
            for (int c : thisCallees[work.poll()]) {
                if (!candidate[c]) {
                    candidate[c] = true;
                    work.add(c);
                }
            }
        }

        // Each candidate's own conditions; the root's are the reach's check, below.
        boolean[] ok = new boolean[n];
        Object[] whyNot = new Object[n]; // a reason, or the index of a callee on the receiver that isn't ok
        for (int m = 0; m < n; m++) {
            if (!candidate[m]) {
                continue;
            }
            PointsToExport.Facts f = known[m];
            if (m == root) {
                ok[m] = true;
            } else if (!f.analysed) {
                whyNot[m] = "no graph";
            } else if (f.thisKeys == null) {
                whyNot[m] = "no receiver";
            } else if (f.thisEscapes) {
                whyNot[m] = "receiver escapes: " + String.join(" | ", f.escapes);
            } else if (f.otherBlocks) {
                whyNot[m] = "blocks: " + (f.blockers == null ? "?" : String.join(" | ", f.blockers));
            } else if (!calleesKnown[m]) {
                whyNot[m] = "calls a method without facts";
            } else {
                ok[m] = true;
            }
        }
        int[][] thisCallers = callersOf(thisCallees);
        fixpoint(candidate, ok, whyNot, thisCallers, root);

        // The root's restricted reach.
        Reach reach = null;
        if (root >= 0) {
            reach = reach(root, known, methods, index, writes, ok, model);
            model.reach = reach.members.size();
            if (reach.failures.isEmpty()) {
                model.verdict = String.format("passed, a reach of %d methods meeting %d constructors", reach.members.size(), reach.targets.size());
            } else {
                model.verdict = "failed (" + reach.failures.get(0) + (reach.failures.size() > 1 ? String.format(", and %d more", reach.failures.size() - 1) : "") + ")";
                ok[root] = false;
                whyNot[root] = "its reach failed the check";
                fixpoint(candidate, ok, whyNot, thisCallers, -1);
            }
        } else {
            model.reach = 0;
            model.verdict = "failed (the root is not in the image)";
        }

        // The copies.
        int[] copyOf = new int[n];
        Arrays.fill(copyOf, -1);
        int copies = 0;
        int constructorsWithCopy = 0;
        for (int m = 0; m < n; m++) {
            if (ok[m]) {
                copyOf[m] = n + copies++;
                if (methods[m].isConstructor()) {
                    constructorsWithCopy++;
                }
            }
        }
        int total = n + copies;
        AnalysisMethod[] allMethods = Arrays.copyOf(methods, total);
        int[][] allCallees = new int[total][];
        boolean[] allBlocked = Arrays.copyOf(blocked, total);
        BitSet[] allWrites = Arrays.copyOf(writes, total);
        String[][] allBlockers = blockers == null ? null : Arrays.copyOf(blockers, total);
        for (int m = 0; m < n; m++) {
            allCallees[m] = redirected(callees[m], methods, ok, copyOf);
        }
        for (int m = 0; m < n; m++) {
            int copy = copyOf[m];
            if (copy < 0) {
                continue;
            }
            allMethods[copy] = methods[m];
            allBlocked[copy] = false;
            if (m == root) {
                allCallees[copy] = reach.targets.stream().mapToInt(c -> copyOf[c]).toArray();
                allWrites[copy] = reach.writes;
            } else {
                int[] other = redirected(otherCallees[m], methods, ok, copyOf);
                int[] own = Arrays.stream(thisCallees[m]).map(c -> copyOf[c]).toArray();
                assert Arrays.stream(own).allMatch(c -> c >= 0) : "a method with a copy calls one without on its receiver";
                allCallees[copy] = concat(other, own);
                allWrites[copy] = (BitSet) writes[m].clone();
            }
            if (allBlockers != null) {
                allBlockers[copy] = m == root ? new String[]{"exception-model reach of " + reach.members.size() + " methods, checked"}
                                : Arrays.stream(blockers[m]).filter(why -> why.startsWith("sync-this ")).toArray(String[]::new);
            }
        }

        model.copies = copies;
        model.constructors = constructors;
        model.constructorsWithCopy = constructorsWithCopy;
        synchronized (model.lines) {
            model.lines.clear();
            model.lines.add("# " + model.summary());
            model.lines.add("# the root's reach: method, own writes, blockers (- if none); then the constructors it meets, whose second kill sets it calls");
            if (reach != null) {
                model.lines.addAll(reach.lines);
                for (int c : reach.targets) {
                    model.lines.add("meets\t" + StableNames.methodKey(methods[c]));
                }
                for (String failure : reach.failures) {
                    model.lines.add("failure\t" + failure);
                }
            }
            model.lines.add("# why candidates have no second kill set, by kind");
            TreeMap<String, Integer> kinds = new TreeMap<>();
            List<String> detailLines = new ArrayList<>();
            for (int m = 0; m < n; m++) {
                if (candidate[m] && !ok[m]) {
                    String why = whyNot[m] instanceof Integer callee ? "calls on its receiver " + StableNames.methodKey(methods[callee]) : String.valueOf(whyNot[m]);
                    String kind = whyNot[m] instanceof Integer ? "calls on its receiver one without" : why.split(":")[0];
                    kinds.merge(kind, 1, Integer::sum);
                    if (detail) {
                        detailLines.add("no-copy\t" + StableNames.methodKey(methods[m]) + "\t" + why);
                    }
                }
            }
            kinds.forEach((kind, count) -> model.lines.add(String.format("# %8d %s", count, kind)));
            detailLines.sort(null);
            model.lines.addAll(detailLines);
        }
        return new Graph(allMethods, allCallees, allBlocked, allWrites, allBlockers, copyOf);
    }

    /** Removes from {@code ok} every candidate that calls on its receiver one that isn't, until nothing changes; the root's own state is left to its check. */
    private static void fixpoint(boolean[] candidate, boolean[] ok, Object[] whyNot, int[][] thisCallers, int root) {
        ArrayDeque<Integer> work = new ArrayDeque<>();
        for (int m = 0; m < ok.length; m++) {
            if (candidate[m] && !ok[m]) {
                work.add(m);
            }
        }
        while (!work.isEmpty()) {
            int c = work.poll();
            for (int m : thisCallers[c]) {
                if (ok[m] && m != root) {
                    ok[m] = false;
                    whyNot[m] = c;
                    work.add(m);
                }
            }
        }
    }

    /** What the root's restricted reach found. */
    private static final class Reach {
        final List<Integer> members = new ArrayList<>();
        final Set<Integer> targets = new LinkedHashSet<>();
        final BitSet writes = new BitSet();
        final List<String> failures = new ArrayList<>();
        final List<String> lines = new ArrayList<>();
    }

    /**
     * The root's reach under the model's cuts and drops, with the root's receiver unpublished: its
     * locks of its receiver are allowed. A constructor with a copy is not entered: the root's copy
     * calls that copy instead. Every other method met is entered, as a call on any object, and may
     * block only as the model allows. Own writes only: the writes of the callees are those of the
     * methods met.
     */
    private static Reach reach(int root, PointsToExport.Facts[] known, AnalysisMethod[] methods, Map<AnalysisMethod, Integer> index, BitSet[] writes, boolean[] ok, ExceptionModel model) {
        Reach reach = new Reach();
        boolean[] entered = new boolean[known.length];
        ArrayDeque<Integer> work = new ArrayDeque<>();
        enter(root, true, known, methods, index, writes, ok, model, reach, entered, work);
        while (!work.isEmpty()) {
            enter(work.poll(), false, known, methods, index, writes, ok, model, reach, entered, work);
        }
        return reach;
    }

    private static void enter(int m, boolean isRoot, PointsToExport.Facts[] known, AnalysisMethod[] methods, Map<AnalysisMethod, Integer> index, BitSet[] writes, boolean[] ok,
                    ExceptionModel model, Reach reach, boolean[] entered, ArrayDeque<Integer> work) {
        PointsToExport.Facts f = known[m];
        String name = StableNames.methodKey(methods[m]);
        reach.members.add(m);
        reach.writes.or(writes[m]);
        reach.lines.add(String.join("\t", isRoot ? "root" : "reach", name, Integer.toString(writes[m].cardinality()), f.blockers == null ? "-" : String.join(" | ", f.blockers)));
        if (!f.analysed) {
            reach.failures.add(name + ": no graph");
        }
        if (isRoot && f.thisEscapes) {
            // Its locks of its receiver are allowed only while the receiver stays unpublished: it may go
            // only where the model says (to the monitor code, which reads and installs its monitor).
            for (String kind : f.escapes) {
                if (model.rootEscapes.stream().noneMatch(kind::startsWith)) {
                    reach.failures.add(name + ": its receiver escapes: " + kind);
                }
            }
            reach.lines.add("root-escapes\t" + String.join(" | ", f.escapes));
        }
        if (f.blocks) {
            if (f.blockers == null) {
                reach.failures.add(name + ": blocks, and why was not kept");
            } else {
                for (String why : f.blockers) {
                    if (why.startsWith("no-facts ")) {
                        continue; // the callees are checked below, after the cuts
                    }
                    if (isRoot && why.startsWith("sync-this ")) {
                        continue; // the root's receiver is unpublished
                    }
                    if (model.allowed.stream().noneMatch(a -> name.startsWith(a.method()) && why.startsWith(a.why()))) {
                        reach.failures.add(name + ": " + why);
                    }
                }
            }
        }
        List<String> only = null;
        for (ExceptionModel.Cut cut : model.cuts) {
            if (name.startsWith(cut.caller())) {
                only = only == null ? new ArrayList<>() : only;
                only.addAll(cut.allowed());
            }
        }
        for (AnalysisMethod callee : f.callees) {
            String calleeName = StableNames.methodKey(callee);
            if (model.drops.stream().anyMatch(calleeName::startsWith)) {
                continue;
            }
            if (only != null && only.stream().noneMatch(calleeName::startsWith)) {
                continue;
            }
            Integer c = index.get(callee);
            if (c == null) {
                reach.failures.add(name + ": calls " + calleeName + ", which has no facts");
            } else if (methods[c].isConstructor() && ok[c]) {
                reach.targets.add(c);
            } else if (!entered[c]) {
                // The root met again is entered as a call on any object: its lock then blocks.
                entered[c] = true;
                work.add(c);
            }
        }
    }

    /** {@code called}, with each constructor that has a copy replaced by its copy. */
    private static int[] redirected(int[] called, AnalysisMethod[] methods, boolean[] ok, int[] copyOf) {
        int[] result = called.clone();
        for (int i = 0; i < result.length; i++) {
            int c = result[i];
            if (ok[c] && methods[c].isConstructor()) {
                result[i] = copyOf[c];
            }
        }
        return result;
    }

    private static int[] concat(int[] a, int[] b) {
        int[] both = Arrays.copyOf(a, a.length + b.length);
        System.arraycopy(b, 0, both, a.length, b.length);
        return both;
    }

    /** The indices of the callees that have facts. */
    private static int[] withFacts(Set<AnalysisMethod> called, Map<AnalysisMethod, Integer> index) {
        int[] ids = new int[called.size()];
        int found = 0;
        for (AnalysisMethod callee : called) {
            Integer id = index.get(callee);
            if (id != null) {
                ids[found++] = id;
            }
        }
        return Arrays.copyOf(ids, found);
    }

    /** Inverts a call graph: each method's callers. */
    private static int[][] callersOf(int[][] callees) {
        int[] count = new int[callees.length];
        for (int[] called : callees) {
            for (int c : called) {
                count[c]++;
            }
        }
        int[][] callers = new int[callees.length][];
        for (int m = 0; m < callees.length; m++) {
            callers[m] = new int[count[m]];
        }
        int[] filled = new int[callees.length];
        for (int m = 0; m < callees.length; m++) {
            for (int c : callees[m]) {
                callers[c][filled[c]++] = m;
            }
        }
        return callers;
    }
}
