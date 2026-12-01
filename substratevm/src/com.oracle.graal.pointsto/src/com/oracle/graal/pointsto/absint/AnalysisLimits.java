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
 * How hard {@link MethodAnalysis} tries before it gives up on a method. Giving up is always sound:
 * the method's result then says nothing.
 *
 * @param wideningDelay rounds of a loop that only join, before the loop's values are widened
 * @param thresholdWidenings how many times a value is widened to the method's next constant; after
 *            that, a bound that still grows goes to the end of its range. Without this, a loop in a
 *            method with hundreds of constants climbs one constant per round
 * @param narrowingPasses passes over a loop after it stabilised, each of which may make its values
 *            smaller again
 * @param maxLoopRounds rounds of one loop after which the analysis gives up on the method; widening
 *            should make this unreachable, so hitting it points to a domain whose widening never
 *            stops
 * @param blockVisitsPerBlock how many times each block may be analyzed on average before the
 *            analysis gives up on the method
 */
public record AnalysisLimits(int wideningDelay, int thresholdWidenings, int narrowingPasses, int maxLoopRounds, int blockVisitsPerBlock) {

    public static final AnalysisLimits DEFAULT = new AnalysisLimits(2, 3, 2, 100, 100);

    public AnalysisLimits {
        if (wideningDelay < 0 || thresholdWidenings < 0 || narrowingPasses < 0 || maxLoopRounds < 1 || blockVisitsPerBlock < 1) {
            throw new IllegalArgumentException("Invalid limits: " + wideningDelay + ", " + thresholdWidenings + ", " + narrowingPasses + ", " + maxLoopRounds + ", " + blockVisitsPerBlock);
        }
    }

    /** The thresholds for the {@code widenings}-th widening of a value, counting from 1. */
    public WideningThresholds thresholdsFor(int widenings, WideningThresholds thresholds) {
        return widenings <= thresholdWidenings ? thresholds : WideningThresholds.NONE;
    }
}
