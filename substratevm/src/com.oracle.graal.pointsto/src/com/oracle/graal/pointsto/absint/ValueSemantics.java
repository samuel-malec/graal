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

import jdk.graal.compiler.nodes.AbstractBeginNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.extended.SwitchNode;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.TriState;

/**
 * What Graal IR values mean in an abstract domain {@code V}: what a node computes from its inputs,
 * when a condition is decided, and what a condition's outcome says about its inputs.
 * {@link MethodAnalysis} does the rest: the order of blocks, merges, loops and widening.
 * <p>
 * Each method must be sound. When the inputs are within the values given, the result must allow
 * every value the node can have when the program runs. The defaults are sound for every node,
 * because {@link #top} is.
 */
public interface ValueSemantics<V> {

    Lattice<V> lattice();

    /**
     * A value that holds for {@code node} wherever the node is used, knowing nothing else about the
     * program. The analysis never goes above it, so it is also what an unknown node gets.
     */
    V top(ValueNode node);

    /** The value that allows nothing, for {@code node}'s kind. */
    V bottom(ValueNode node);

    /**
     * The value of {@code node} computed from the values of its inputs. The analysis meets the
     * result with {@link #top}, so an implementation may return anything at least as large.
     */
    default V evaluate(ValueNode node, Values<V> values) {
        return top(node);
    }

    /**
     * Whether {@code condition} is always true or always false given {@code values}. The analysis
     * handles negations, constants and short-circuit ors itself, and asks only about the other
     * conditions.
     */
    default TriState evaluate(LogicNode condition, Values<V> values) {
        return TriState.UNKNOWN;
    }

    /**
     * Narrows the inputs of {@code condition} through {@code refiner}, knowing that the condition
     * evaluated to {@code outcome}. Called only for the conditions {@link #evaluate(LogicNode,
     * Values)} is asked about.
     */
    default void refine(LogicNode condition, boolean outcome, Refiner<V> refiner) {
    }

    /** Narrows the switch's inputs through {@code refiner}, knowing that it went to {@code successor}. */
    default void refine(SwitchNode switchNode, AbstractBeginNode successor, Refiner<V> refiner) {
    }

    /**
     * What a load of {@code field} gives after a store of a value within {@code value}, or null if
     * unknown. Not always the value itself: a store to a {@code byte} or {@code boolean} field
     * truncates an {@code int}.
     */
    default V stored(ResolvedJavaField field, V value) {
        return null;
    }

    /** The value of the {@code int} constant {@code value}, or null if the domain can't say. */
    default V intConstant(int value) {
        return null;
    }

    /** The values known at the point being evaluated. */
    interface Values<V> {

        V valueOf(ValueNode node);

        TriState evaluate(LogicNode condition);
    }

    /** Records what a condition's outcome tells about values, from that point on. */
    interface Refiner<V> extends Values<V> {

        /**
         * Records that {@code node} is within {@code value}. Returns false if that leaves {@code node}
         * no possible value, which means the path cannot run; further calls have no effect then.
         */
        boolean narrow(ValueNode node, V value);
    }
}
