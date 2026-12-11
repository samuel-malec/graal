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

import java.util.Arrays;
import java.util.BitSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.meta.AnalysisMethod;

/**
 * Computes each method's kill set: the memory that a call to the method may write, including
 * through everything it calls: {@code any}, or a set of fields, array kinds and VM locations, with
 * {@code init} if it allocates.
 * <p>
 * A method's kill set is {@code any} if it, or anything it may call:
 * <ul>
 * <li>has a memory effect the collected information can't name,</li>
 * <li>acquires or releases (a lock, a volatile access, a fence, an atomic update), which may order
 * this thread with another,</li>
 * <li>makes a call the points-to analysis could not resolve, or</li>
 * <li>calls a method with no collected information.</li>
 * </ul>
 * Otherwise its kill set is the union of its own writes and those of its callees.
 */
final class KillSetComputation {

    private KillSetComputation() {
    }

    /**
     * Works out the kill set of every method with facts: one whose graph was read, or whose flows
     * have calls. The locations are numbered in the order of their names, so each method's set lists
     * them in that order. {@code diagnose}: the table also keeps why each method blocks and its
     * callees, for blockers.txt (measurement only; the kill sets are the same). {@code harmless}:
     * measurement only and never sound, the methods whose names (as in kills.txt) start with one of
     * these prefixes call nothing and block nothing; they keep their own writes. Empty for real kill
     * sets. {@code model}: the exception model, which adds a second kill set for the methods that keep
     * their receiver unpublished ({@link UnpublishedCopies}); null when it is off.
     */
    static KillSetTable compute(List<PointsToExport.Facts> all, boolean diagnose, List<String> harmless, ExceptionModel model) {
        PointsToExport.Facts[] known = all.stream().filter(f -> f.analysed || !f.callees.isEmpty()).toArray(PointsToExport.Facts[]::new);
        int n = known.length;
        AnalysisMethod[] methods = new AnalysisMethod[n];
        Map<AnalysisMethod, Integer> method = new HashMap<>(2 * n);
        for (int m = 0; m < n; m++) {
            methods[m] = known[m].method;
            method.put(methods[m], m);
        }

        Set<Object> written = new HashSet<>();
        for (PointsToExport.Facts f : known) {
            written.addAll(f.writes);
        }
        written.add(LocationIdentity.init());
        Object[] locations = written.toArray();
        String[] names = new String[locations.length];
        Integer[] order = new Integer[locations.length];
        for (int l = 0; l < locations.length; l++) {
            names[l] = StableNames.locationName(locations[l]);
            order[l] = l;
        }
        Arrays.sort(order, (a, b) -> names[a].compareTo(names[b]));
        Object[] sorted = new Object[locations.length];
        String[] sortedNames = new String[locations.length];
        Map<Object, Integer> location = new HashMap<>(2 * locations.length);
        for (int l = 0; l < order.length; l++) {
            sorted[l] = locations[order[l]];
            sortedNames[l] = names[order[l]];
            location.put(sorted[l], l);
        }
        int init = location.get(LocationIdentity.init());

        int[][] callees = new int[n][];
        boolean[] blocked = new boolean[n];
        BitSet[] writes = new BitSet[n];
        int leaves = 0;
        for (int m = 0; m < n; m++) {
            PointsToExport.Facts f = known[m];
            if (!harmless.isEmpty() && isHarmless(methods[m], harmless)) {
                // What-if, never sound: a leaf that writes only what it writes itself.
                callees[m] = new int[0];
                blocked[m] = false;
                leaves++;
            } else {
                callees[m] = withFacts(f.callees, method);
                boolean callsWithoutFacts = callees[m].length < f.callees.size();
                blocked[m] = f.blocks || callsWithoutFacts;
                if (diagnose && callsWithoutFacts) {
                    for (AnalysisMethod callee : f.callees) {
                        if (!method.containsKey(callee)) {
                            f.block("no-facts " + callee.format("%H.%n(%p)"));
                        }
                    }
                }
            }
            BitSet own = new BitSet(sorted.length);
            for (Object w : f.writes) {
                own.set(location.get(w));
            }
            if (f.allocates) {
                own.set(init);
            }
            writes[m] = own;
        }

        String[][] blockers = null;
        if (diagnose) {
            blockers = new String[n][];
            for (int m = 0; m < n; m++) {
                Set<String> why = known[m].blockers;
                blockers[m] = why == null ? new String[0] : why.toArray(new String[0]);
            }
        }
        AnalysisMethod[] nodes = methods;
        int[] copyOf = null;
        if (model != null) {
            // Before the steps below, which then run on the graph with the copies.
            UnpublishedCopies.Graph withCopies = UnpublishedCopies.add(known, methods, method, callees, blocked, writes, blockers, model, model.detail);
            nodes = withCopies.methods();
            callees = withCopies.callees();
            blocked = withCopies.blocked();
            writes = withCopies.writes();
            blockers = withCopies.blockers();
            copyOf = withCopies.copyOf();
        }
        boolean[] any = reaching(callees, blocked);
        closeOverCallees(callees, any, writes);
        PointsToExport.harmlessLeaves = leaves;
        return new KillSetTable(nodes, n, method, copyOf, any, writes, sorted, sortedNames, blockers, diagnose ? callees : null);
    }

    /** Whether a method's name, as in kills.txt, starts with one of the what-if's prefixes. */
    private static boolean isHarmless(AnalysisMethod method, List<String> prefixes) {
        String name = StableNames.methodKey(method);
        for (String prefix : prefixes) {
            if (name.startsWith(prefix)) {
                return true;
            }
        }
        return false;
    }

    /** The indices of the callees that have collected information. */
    private static int[] withFacts(Set<AnalysisMethod> called, Map<AnalysisMethod, Integer> method) {
        int[] ids = new int[called.size()];
        int known = 0;
        for (AnalysisMethod callee : called) {
            Integer id = method.get(callee);
            if (id != null) {
                ids[known++] = id;
            }
        }
        return Arrays.copyOf(ids, known);
    }

    /** Marks the blocked methods and every method that may reach one of them through calls. */
    private static boolean[] reaching(int[][] callees, boolean[] blocked) {
        int[][] callers = callersOf(callees);
        boolean[] found = blocked.clone();
        int[] work = new int[callees.length];
        int size = 0;
        for (int m = 0; m < callees.length; m++) {
            if (found[m]) {
                work[size++] = m;
            }
        }
        while (size > 0) {
            int callee = work[--size];
            for (int caller : callers[callee]) {
                if (!found[caller]) {
                    found[caller] = true;
                    work[size++] = caller;
                }
            }
        }
        return found;
    }

    /** Inverts the call graph: each method's callers. */
    private static int[][] callersOf(int[][] callees) {
        int[] callerCount = new int[callees.length];
        for (int[] called : callees) {
            for (int callee : called) {
                callerCount[callee]++;
            }
        }
        int[][] callers = new int[callees.length][];
        for (int m = 0; m < callees.length; m++) {
            callers[m] = new int[callerCount[m]];
        }
        int[] filled = new int[callees.length];
        for (int m = 0; m < callees.length; m++) {
            for (int callee : callees[m]) {
                callers[callee][filled[callee]++] = m;
            }
        }
        return callers;
    }

    /**
     * For every method that is not {@code any}, adds the writes of everything it may call. Such a
     * method only calls methods that are not {@code any} either, so those can be skipped. Uses an
     * iterative Tarjan's algorithm: each
     * strongly connected component gets one shared set, computed after all the components it
     * calls.
     */
    private static void closeOverCallees(int[][] callees, boolean[] any, BitSet[] written) {
        int n = callees.length;
        int[] index = new int[n]; // visit order, -1 if not visited yet
        int[] low = new int[n]; // lowest index reachable within the component
        Arrays.fill(index, -1);
        boolean[] onStack = new boolean[n];
        int[] stack = new int[n]; // visited methods whose component isn't finished
        int stackSize = 0;
        int[] work = new int[n]; // the current DFS path
        int[] next = new int[n]; // next callee to visit, per method
        int[] group = new int[n]; // members of the component being finished
        int[] groupOf = new int[n];
        Arrays.fill(groupOf, -1);
        int groups = 0;
        int visited = 0;

        for (int root = 0; root < n; root++) {
            if (any[root] || index[root] >= 0) {
                continue;
            }
            int workSize = 0;
            index[root] = low[root] = visited++;
            stack[stackSize++] = root;
            onStack[root] = true;
            next[root] = 0;
            work[workSize++] = root;
            while (workSize > 0) {
                int m = work[workSize - 1];
                boolean descended = false;
                while (next[m] < callees[m].length) {
                    int c = callees[m][next[m]++];
                    if (index[c] < 0) { // descend into c, come back to m later
                        index[c] = low[c] = visited++;
                        stack[stackSize++] = c;
                        onStack[c] = true;
                        next[c] = 0;
                        work[workSize++] = c;
                        descended = true;
                        break;
                    }
                    if (onStack[c]) {
                        low[m] = Math.min(low[m], index[c]);
                    }
                }
                if (descended) {
                    continue;
                }
                // All callees of m are done.
                workSize--;
                if (workSize > 0) {
                    int caller = work[workSize - 1];
                    low[caller] = Math.min(low[caller], low[m]);
                }
                if (low[m] == index[m]) { // m is the root of a finished component
                    int members = 0;
                    int member;
                    do {
                        member = stack[--stackSize];
                        onStack[member] = false;
                        groupOf[member] = groups;
                        group[members++] = member;
                    } while (member != m);
                    BitSet joined = new BitSet();
                    for (int i = 0; i < members; i++) {
                        joined.or(written[group[i]]);
                        for (int c : callees[group[i]]) {
                            if (groupOf[c] != groups) {
                                joined.or(written[c]);
                            }
                        }
                    }
                    for (int i = 0; i < members; i++) {
                        written[group[i]] = joined;
                    }
                    groups++;
                }
            }
        }
    }
}
