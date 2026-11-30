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
package com.oracle.graal.pointsto.absint;

import java.util.Arrays;

import jdk.graal.compiler.nodes.ConstantNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.vm.ci.meta.JavaConstant;

/**
 * The integer constants of a method, sorted. When a loop's bound keeps growing, widening moves it
 * to the next of these constants before it moves it to the end of the range. A loop such as
 * {@code for (i = 0; i < 100; i++)} then stops at {@code [0, 100]} instead of losing the bound.
 */
public final class WideningThresholds {

    public static final WideningThresholds NONE = new WideningThresholds(new long[0]);

    private final long[] sorted;

    private WideningThresholds(long[] sorted) {
        this.sorted = sorted;
    }

    /** The integer constants that appear in {@code graph}. */
    public static WideningThresholds of(StructuredGraph graph) {
        long[] values = new long[16];
        int count = 0;
        for (ConstantNode constant : graph.getNodes().filter(ConstantNode.class)) {
            JavaConstant javaConstant = constant.asJavaConstant();
            if (javaConstant != null && javaConstant.getJavaKind().isNumericInteger()) {
                if (count == values.length) {
                    values = Arrays.copyOf(values, count * 2);
                }
                values[count++] = javaConstant.asLong();
            }
        }
        long[] sorted = Arrays.stream(values, 0, count).sorted().distinct().toArray();
        return sorted.length == 0 ? NONE : new WideningThresholds(sorted);
    }

    /** The smallest constant that is at least {@code value} and at most {@code max}, else {@code max}. */
    public long above(long value, long max) {
        int index = Arrays.binarySearch(sorted, value);
        int at = index >= 0 ? index : -index - 1;
        if (at < sorted.length && sorted[at] <= max) {
            return sorted[at];
        }
        return max;
    }

    /** The largest constant that is at most {@code value} and at least {@code min}, else {@code min}. */
    public long below(long value, long min) {
        int index = Arrays.binarySearch(sorted, value);
        int at = index >= 0 ? index : -index - 2;
        if (at >= 0 && sorted[at] >= min) {
            return sorted[at];
        }
        return min;
    }

    @Override
    public String toString() {
        return Arrays.toString(sorted);
    }
}
