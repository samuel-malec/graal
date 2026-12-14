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
 * Computes the kill set of each summarized method: the memory a call to the method may write,
 * including through all methods it may call. The kill set is either {@link LocationIdentity#any()
 * any} or a set of fields, array element kinds and other locations, with
 * {@link LocationIdentity#init()} if the method allocates.
 * <p>
 * A method's kill set is {@code any} if the method itself, or any method it may transitively call,
 * has an effect that forces {@code any} (see {@link SideEffectSummaries}) or calls a method without
 * a summary. Otherwise it is the union of the writes of the method and of all methods it may call.
 */
final class KillSetComputation {

    private KillSetComputation() {
    }

    /**
     * Computes the kill sets of all methods that have a graph or calls. Locations are numbered in
     * the order of their {@link SideEffectSummaries#locationName names}, so every kill set lists its
     * locations in a deterministic order. If {@code rules} are given, methods that keep their
     * receiver unpublished get a second kill set ({@link UnpublishedReceiverKillSets}).
     */
    static KillSetTable compute(List<MethodSummary> all, StackTraceRules rules) {
        MethodSummary[] summaries = all.stream().filter(s -> s.hasGraph || !s.callees.isEmpty()).toArray(MethodSummary[]::new);
        int n = summaries.length;
        AnalysisMethod[] methods = new AnalysisMethod[n];
        Map<AnalysisMethod, Integer> index = new HashMap<>(2 * n);
        for (int m = 0; m < n; m++) {
            methods[m] = summaries[m].method;
            index.put(methods[m], m);
        }

        Set<Object> written = new HashSet<>();
        for (MethodSummary summary : summaries) {
            written.addAll(summary.writes);
        }
        written.add(LocationIdentity.init());
        Object[] unsorted = written.toArray();
        String[] names = new String[unsorted.length];
        Integer[] order = new Integer[unsorted.length];
        for (int l = 0; l < unsorted.length; l++) {
            names[l] = SideEffectSummaries.locationName(unsorted[l]);
            order[l] = l;
        }
        Arrays.sort(order, (a, b) -> names[a].compareTo(names[b]));
        Object[] locations = new Object[unsorted.length];
        Map<Object, Integer> locationIndex = new HashMap<>(2 * unsorted.length);
        for (int l = 0; l < order.length; l++) {
            locations[l] = unsorted[order[l]];
            locationIndex.put(locations[l], l);
        }
        int init = locationIndex.get(LocationIdentity.init());

        int[][] callees = new int[n][];
        boolean[] killsAny = new boolean[n];
        BitSet[] writes = new BitSet[n];
        for (int m = 0; m < n; m++) {
            MethodSummary summary = summaries[m];
            callees[m] = summarized(summary.callees, index);
            killsAny[m] = summary.killsAny || callees[m].length < summary.callees.size();
            BitSet own = new BitSet(locations.length);
            for (Object location : summary.writes) {
                own.set(locationIndex.get(location));
            }
            if (summary.allocates) {
                own.set(init);
            }
            writes[m] = own;
        }

        AnalysisMethod[] nodes = methods;
        int[] unpublishedNode = null;
        UnpublishedReceiverKillSets.Result unpublished = null;
        if (rules != null) {
            UnpublishedReceiverKillSets.Graph graph = UnpublishedReceiverKillSets.add(summaries, methods, index, callees, killsAny, writes, rules);
            nodes = graph.methods();
            callees = graph.callees();
            killsAny = graph.killsAny();
            writes = graph.writes();
            unpublishedNode = graph.unpublishedNode();
            unpublished = graph.result();
        }
        boolean[] any = reachesAny(callees, killsAny);
        addCalleeWrites(callees, any, writes);
        return new KillSetTable(nodes, n, index, unpublishedNode, any, writes, locations, unpublished);
    }

    /** The indices of the methods in {@code called} that have a summary. */
    static int[] summarized(Set<AnalysisMethod> called, Map<AnalysisMethod, Integer> index) {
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

    /** Marks the methods that kill any themselves and every method that may call one of them, transitively. */
    private static boolean[] reachesAny(int[][] callees, boolean[] killsAny) {
        int[][] callers = callers(callees);
        boolean[] found = killsAny.clone();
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

    /** Inverts a call graph: the callers of each method. */
    static int[][] callers(int[][] callees) {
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
     * Adds the writes of all transitive callees to the kill set of every method that does not kill
     * {@code any}. Such a method only calls methods that do not kill {@code any} either. The
     * strongly connected components of the call graph are found with an iterative version of
     * Tarjan's algorithm; the members of a component share one set, which is computed after the sets
     * of all components it calls.
     */
    private static void addCalleeWrites(int[][] callees, boolean[] any, BitSet[] written) {
        int n = callees.length;
        int[] index = new int[n]; // visit order, -1 if not visited yet
        int[] low = new int[n]; // lowest index reachable within the component
        Arrays.fill(index, -1);
        boolean[] onStack = new boolean[n];
        int[] stack = new int[n]; // visited methods whose component is not finished
        int stackSize = 0;
        int[] work = new int[n]; // the current depth-first path
        int[] next = new int[n]; // the next callee to visit, per method
        int[] component = new int[n]; // members of the component being finished
        int[] componentOf = new int[n];
        Arrays.fill(componentOf, -1);
        int components = 0;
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
                    if (index[c] < 0) {
                        // Visit c first, then continue with m.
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
                // All callees of m are visited.
                workSize--;
                if (workSize > 0) {
                    int caller = work[workSize - 1];
                    low[caller] = Math.min(low[caller], low[m]);
                }
                if (low[m] == index[m]) {
                    // m is the root of a finished component.
                    int members = 0;
                    int member;
                    do {
                        member = stack[--stackSize];
                        onStack[member] = false;
                        componentOf[member] = components;
                        component[members++] = member;
                    } while (member != m);
                    BitSet joined = new BitSet();
                    for (int i = 0; i < members; i++) {
                        joined.or(written[component[i]]);
                        for (int c : callees[component[i]]) {
                            if (componentOf[c] != components) {
                                joined.or(written[c]);
                            }
                        }
                    }
                    for (int i = 0; i < members; i++) {
                        written[component[i]] = joined;
                    }
                    components++;
                }
            }
        }
    }
}
