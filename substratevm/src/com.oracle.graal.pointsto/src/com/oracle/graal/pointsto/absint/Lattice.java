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

/**
 * The operations {@link MethodAnalysis} needs on the values of an abstract domain. Values are
 * immutable: no operation changes the values it is given.
 * <p>
 * The names are the ones abstract interpretation uses. {@link #join} allows what either side
 * allows, and {@link #meet} allows only what both sides allow. Graal's stamps use the opposite
 * names; see {@link StampSemantics}.
 */
public interface Lattice<V> {

    /** Whether {@code value} allows nothing, which means the code that would see it cannot run. */
    boolean isBottom(V value);

    /**
     * Whether everything {@code a} allows is also allowed by {@code b}. An implementation may answer
     * false when it can't tell; the analysis then only iterates longer.
     */
    boolean leq(V a, V b);

    /** Allows everything that {@code a} or {@code b} allows. */
    V join(V a, V b);

    /**
     * Allows only what both {@code a} and {@code b} allow. If {@code b} describes another kind of
     * value than {@code a} (it can't, in a correct analysis), the result is {@code a}: callers put
     * first the value they trust more.
     */
    V meet(V a, V b);

    /**
     * Allows at least everything {@code previous} and {@code next} allow, and makes a loop's values
     * stop growing after a few rounds: any sequence {@code x1 = widen(x0, y0)},
     * {@code x2 = widen(x1, y1)} and so on must become constant.
     *
     * @param thresholds constants of the method being analyzed, where it's worth stopping before
     *            giving up on a bound
     */
    V widen(V previous, V next, WideningThresholds thresholds);
}
