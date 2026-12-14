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

import java.io.PrintWriter;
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
 * The kill sets computed by {@link KillSetComputation}: for each summarized method, either
 * {@code any} or the set of locations a call to it may write. A location is an
 * {@link AnalysisField}, a {@link JavaKind} for the elements of arrays of that kind
 * ({@link JavaKind#Byte} also stands for boolean arrays), or a {@link LocationIdentity}:
 * {@link LocationIdentity#init()} if the method allocates, or another location of the VM.
 * <p>
 * If unpublished receivers are tracked, some methods also have a second kill set
 * ({@link #unpublishedWrites}) that applies to calls whose receiver no other thread can reference
 * yet.
 * <p>
 * Safe for concurrent reads.
 */
public final class KillSetTable {
    /** The summarized methods, followed by the second kill sets of methods that have one. */
    private final AnalysisMethod[] nodes;
    /** The number of summarized methods. */
    private final int summarized;
    /** For each summarized method, the node of its second kill set or -1; null if unpublished receivers are not tracked. */
    private final int[] unpublishedNode;
    private final Map<AnalysisMethod, Integer> index;
    private final boolean[] any;
    private final BitSet[] written;
    /** All written locations, sorted by name. */
    private final Object[] locations;
    /** For each node, its locations as an array, created on first use. */
    private final AtomicReferenceArray<Object[]> writes;
    private final UnpublishedReceiverKillSets.Result unpublished;

    KillSetTable(AnalysisMethod[] nodes, int summarized, Map<AnalysisMethod, Integer> index, int[] unpublishedNode, boolean[] any, BitSet[] written, Object[] locations,
                    UnpublishedReceiverKillSets.Result unpublished) {
        this.nodes = nodes;
        this.summarized = summarized;
        this.unpublishedNode = unpublishedNode;
        this.index = index;
        this.any = any;
        this.written = written;
        this.locations = locations;
        this.writes = new AtomicReferenceArray<>(nodes.length);
        this.unpublished = unpublished;
    }

    /** The number of summarized methods. */
    public int size() {
        return summarized;
    }

    /**
     * The locations a call to {@code method} may write, sorted by name, or null if the call may
     * write any location (its kill set is {@code any}, or the method has no summary).
     */
    public Object[] writes(AnalysisMethod method) {
        Integer m = index.get(method);
        return m == null ? null : writesAt(m);
    }

    /**
     * The locations a call to {@code method} may write if no other thread can reference its receiver
     * yet, as for {@link #writes}. Null if the call may write any location, including if the method
     * has no second kill set.
     */
    public Object[] unpublishedWrites(AnalysisMethod method) {
        Integer m = index.get(method);
        return m == null || unpublishedNode == null || unpublishedNode[m] < 0 ? null : writesAt(unpublishedNode[m]);
    }

    /**
     * Whether {@code method} has a second kill set (which may still be {@code any}), that is, whether
     * it keeps its receiver unpublished.
     */
    public boolean keepsReceiverUnpublished(AnalysisMethod method) {
        Integer m = index.get(method);
        return m != null && unpublishedNode != null && unpublishedNode[m] >= 0;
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

    /**
     * Prints one line per method key ({@link SideEffectSummaries#methodKey}), sorted: the key, a tab,
     * and either {@code any} or the comma-separated, sorted names of the written locations
     * ({@link SideEffectSummaries#locationName}). Methods that share a key (hidden classes with the
     * same name) share a line. A second kill set is printed with {@code " [unpublished]"} after the
     * key. If unpublished receivers are tracked, a summary line starting with {@code #} comes first.
     */
    public void print(PrintWriter out) {
        if (unpublished != null) {
            out.println("# " + unpublished);
        }
        TreeMap<String, List<Integer>> byKey = new TreeMap<>();
        for (int m = 0; m < nodes.length; m++) {
            String key = SideEffectSummaries.methodKey(nodes[m]) + (m < summarized ? "" : " [unpublished]");
            byKey.computeIfAbsent(key, k -> new ArrayList<>()).add(m);
        }
        for (Map.Entry<String, List<Integer>> entry : byKey.entrySet()) {
            List<Integer> same = entry.getValue();
            StringBuilder line = new StringBuilder(entry.getKey()).append('\t');
            if (same.stream().anyMatch(m -> any[m])) {
                line.append("any");
            } else {
                BitSet union = new BitSet();
                same.forEach(m -> union.or(written[m]));
                // Different locations can share a name, for example fields of hidden classes.
                TreeSet<String> names = new TreeSet<>();
                for (int l = union.nextSetBit(0); l >= 0; l = union.nextSetBit(l + 1)) {
                    names.add(SideEffectSummaries.locationName(locations[l]));
                }
                line.append(String.join(",", names));
            }
            out.println(line);
        }
    }
}
