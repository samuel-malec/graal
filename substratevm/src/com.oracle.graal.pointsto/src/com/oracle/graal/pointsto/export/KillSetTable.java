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
import java.util.BitSet;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.concurrent.atomic.AtomicReferenceArray;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.meta.AnalysisField;
import com.oracle.graal.pointsto.meta.AnalysisMethod;

import jdk.vm.ci.meta.JavaKind;

/**
 * What a call to each method may write, as {@link KillSetComputation} works it out: for each method
 * with facts, {@code any} or a set of locations. A location is an {@link AnalysisField}, a
 * {@link JavaKind} for the elements of arrays of that kind ({@link JavaKind#Byte} also stands for
 * boolean arrays), or a {@link LocationIdentity}: {@link LocationIdentity#init()} if the method
 * allocates, or a location of the VM. Safe to read from several threads.
 */
public final class KillSetTable {
    /** The methods with facts, then, with the exception model, the methods with a second kill set again ({@link #copyOf}). */
    private final AnalysisMethod[] methods;
    /** How many methods have facts: the nodes before the second kill sets. */
    private final int normal;
    /** Exception model: per method with facts, the node of its second kill set, or -1; null when the model is off. */
    private final int[] copyOf;
    private final Map<AnalysisMethod, Integer> index;
    private final boolean[] any;
    private final BitSet[] written;
    /** Every location some method writes, in the order of their names. */
    private final Object[] locations;
    private final String[] names;
    /** Per method, its locations as an array, made on first use. */
    private final AtomicReferenceArray<Object[]> writes;
    /** Measurement only: per method, why it blocks (empty if it doesn't); null unless diagnosed. */
    private final String[][] blockers;
    /** Measurement only: per method, the indices of its callees with facts; null unless diagnosed. */
    private final int[][] callees;

    KillSetTable(AnalysisMethod[] methods, int normal, Map<AnalysisMethod, Integer> index, int[] copyOf, boolean[] any, BitSet[] written, Object[] locations, String[] names,
                    String[][] blockers, int[][] callees) {
        this.methods = methods;
        this.normal = normal;
        this.copyOf = copyOf;
        this.index = index;
        this.any = any;
        this.written = written;
        this.locations = locations;
        this.names = names;
        this.writes = new AtomicReferenceArray<>(methods.length);
        this.blockers = blockers;
        this.callees = callees;
    }

    /** The number of methods with facts. */
    public int size() {
        return normal;
    }

    /** Exception model: the number of methods with a second kill set, for calls on an object no other thread can see yet. */
    public int unpublishedCopies() {
        return methods.length - normal;
    }

    /** A node's name: as in {@code kills.txt}, with {@code [unpublished]} for a second kill set. */
    private String nodeName(int m) {
        return m < normal ? StableNames.methodKey(methods[m]) : StableNames.methodKey(methods[m]) + " [unpublished]";
    }

    /** A method's index in {@link #blockerLines}, or -1 if it has no facts. */
    public int indexOf(AnalysisMethod method) {
        Integer m = index.get(method);
        return m == null ? -1 : m;
    }

    /** Whether the table keeps why methods block, for {@link #blockerLines}. */
    public boolean diagnosed() {
        return blockers != null;
    }

    /**
     * Measurement only: {@code blockers.txt}, one line per method with facts, in index order (then, with
     * the exception model, one per second kill set, named with {@code [unpublished]}): the
     * index, the name as in {@code kills.txt}, {@code any} or the number of locations it writes,
     * why it blocks ({@code " | "}-separated, each a kind and a detail; {@code -} if it doesn't),
     * and the indices of its callees with facts (comma-separated; {@code -} if none). Enough to work
     * out again which methods are {@code any} and through which callee. Call
     * {@link PointsToExport#nameMethods} first.
     */
    public List<String> blockerLines() {
        List<String> lines = new ArrayList<>(methods.length + 1);
        lines.add("# index\tname\tany or the number of locations written\tblockers\tcallees with facts");
        for (int m = 0; m < methods.length; m++) {
            StringBuilder line = new StringBuilder().append(m).append('\t').append(nodeName(m)).append('\t');
            line.append(any[m] ? "any" : Integer.toString(written[m].cardinality())).append('\t');
            line.append(blockers[m].length == 0 ? "-" : String.join(" | ", blockers[m])).append('\t');
            if (callees[m].length == 0) {
                line.append('-');
            } else {
                for (int i = 0; i < callees[m].length; i++) {
                    line.append(i == 0 ? "" : ",").append(callees[m][i]);
                }
            }
            lines.add(line.toString());
        }
        return lines;
    }

    /**
     * What a call to {@code method} may write, in the order of the locations' names; null for
     * anything: its kill set is {@code any}, or it has no facts.
     */
    public Object[] writes(AnalysisMethod method) {
        Integer m = index.get(method);
        return m == null ? null : writesAt(m);
    }

    /**
     * Exception model: what a call to {@code method} may write when no other thread can see its
     * receiver yet, as {@link #writes}; null for anything, also when it has no second kill set.
     */
    public Object[] unpublishedWrites(AnalysisMethod method) {
        Integer m = index.get(method);
        return m == null || copyOf == null || copyOf[m] < 0 ? null : writesAt(copyOf[m]);
    }

    /** Exception model: whether {@code method} has a second kill set, {@code any} or not: whether it keeps its receiver unpublished. */
    public boolean keepsReceiverUnpublished(AnalysisMethod method) {
        Integer m = index.get(method);
        return m != null && copyOf != null && copyOf[m] >= 0;
    }

    private Object[] writesAt(int m) {
        if (any[m]) {
            return null;
        }
        Object[] found = writes.get(m);
        if (found == null) {
            BitSet set = written[m];
            found = new Object[set.cardinality()];
            int i = 0;
            for (int l = set.nextSetBit(0); l >= 0; l = set.nextSetBit(l + 1)) {
                found[i++] = locations[l];
            }
            writes.set(m, found);
        }
        return found;
    }

    /** {@code kills.txt}: its lines, and how many names more than one method has. */
    public record KillsText(List<String> lines, int sharedNames, int methodsSharingNames) {
    }

    /**
     * {@code kills.txt}: one line per method name, sorted, with the name, a tab, then {@code any} or
     * the names of what it writes, comma-separated and sorted. Methods that share a name (hidden
     * classes with the same code) share a line: {@code any} if one of them is, else the union of
     * their sets. With the exception model, each second kill set has a line of its own, the name
     * followed by {@code [unpublished]}. Call {@link PointsToExport#nameMethods} first.
     */
    public KillsText lines() {
        TreeMap<String, List<Integer>> byName = new TreeMap<>();
        for (int m = 0; m < methods.length; m++) {
            byName.computeIfAbsent(nodeName(m), k -> new ArrayList<>()).add(m);
        }
        List<String> lines = new ArrayList<>(byName.size());
        int sharedNames = 0;
        int sharing = 0;
        for (Map.Entry<String, List<Integer>> entry : byName.entrySet()) {
            List<Integer> same = entry.getValue();
            if (same.size() > 1) {
                sharedNames++;
                sharing += same.size();
            }
            StringBuilder line = new StringBuilder(entry.getKey()).append('\t');
            if (same.stream().anyMatch(m -> any[m])) {
                line.append("any");
            } else {
                BitSet union = new BitSet();
                same.forEach(m -> union.or(written[m]));
                // Two locations may share a name (a VM location's or a hidden class's field): once in the line.
                TreeSet<String> writtenNames = new TreeSet<>();
                for (int l = union.nextSetBit(0); l >= 0; l = union.nextSetBit(l + 1)) {
                    writtenNames.add(names[l]);
                }
                line.append(String.join(",", writtenNames));
            }
            lines.add(line.toString());
        }
        return new KillsText(lines, sharedNames, sharing);
    }
}
