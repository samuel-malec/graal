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

import jdk.graal.compiler.core.common.type.AbstractObjectStamp;
import jdk.graal.compiler.core.common.type.FloatStamp;
import jdk.graal.compiler.core.common.type.IntegerStamp;
import jdk.graal.compiler.core.common.type.Stamp;
import jdk.graal.compiler.core.common.type.StampFactory;
import jdk.graal.compiler.nodes.AbstractBeginNode;
import jdk.graal.compiler.nodes.BinaryOpLogicNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.NodeView;
import jdk.graal.compiler.nodes.UnaryOpLogicNode;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.calc.BinaryNode;
import jdk.graal.compiler.nodes.calc.ConditionalNode;
import jdk.graal.compiler.nodes.calc.SignedDivNode;
import jdk.graal.compiler.nodes.calc.SignedRemNode;
import jdk.graal.compiler.nodes.calc.UnaryNode;
import jdk.graal.compiler.nodes.extended.IntegerSwitchNode;
import jdk.graal.compiler.nodes.extended.SwitchNode;
import jdk.graal.compiler.nodes.spi.ValueProxy;
import jdk.vm.ci.code.CodeUtil;
import jdk.vm.ci.meta.JavaKind;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.TriState;

/**
 * Graal's stamps as an abstract domain. The compiler already knows how every arithmetic node
 * transforms stamps ({@code foldStamp}), when a comparison is decided ({@code tryFold}) and what a
 * comparison's outcome says about its operands ({@code getSucceedingStampForX}). These are sound,
 * follow Java's overflow rules, and give results in the form the compiler consumes, so this domain
 * reuses them rather than reimplementing intervals.
 * <p>
 * A node's own stamp is its {@linkplain #top top}: the compiler guarantees it wherever the node is
 * used. The analysis therefore only ever narrows what the graph already says.
 * <p>
 * Graal's stamps call the union {@code meet} and the intersection {@code join}, the opposite of the
 * names in {@link Lattice}. {@link StampLattice} maps one to the other.
 */
public final class StampSemantics implements ValueSemantics<Stamp> {

    public static final StampSemantics INSTANCE = new StampSemantics();

    private static final StampLattice LATTICE = new StampLattice();

    private StampSemantics() {
    }

    @Override
    public Lattice<Stamp> lattice() {
        return LATTICE;
    }

    @Override
    public Stamp top(ValueNode node) {
        return node.stamp(NodeView.DEFAULT);
    }

    @Override
    public Stamp bottom(ValueNode node) {
        return node.stamp(NodeView.DEFAULT).empty();
    }

    @Override
    public Stamp evaluate(ValueNode node, Values<Stamp> values) {
        if (node instanceof ValueProxy proxy) {
            /* A Pi or proxy has the same value as the node it stands for, and its own stamp holds. */
            return LATTICE.meet(values.valueOf(proxy.getOriginalNode()), top(node));
        }
        if (node instanceof UnaryNode unary) {
            return unary.foldStamp(values.valueOf(unary.getValue()));
        }
        if (node instanceof BinaryNode binary) {
            return binary.foldStamp(values.valueOf(binary.getX()), values.valueOf(binary.getY()));
        }
        if (node instanceof SignedDivNode div) {
            return IntegerStamp.OPS.getDiv().foldStamp(values.valueOf(div.getX()), values.valueOf(div.getY()));
        }
        if (node instanceof SignedRemNode rem) {
            return IntegerStamp.OPS.getRem().foldStamp(values.valueOf(rem.getX()), values.valueOf(rem.getY()));
        }
        if (node instanceof ConditionalNode conditional) {
            TriState outcome = values.evaluate(conditional.condition());
            if (outcome.isTrue()) {
                return values.valueOf(conditional.trueValue());
            } else if (outcome.isFalse()) {
                return values.valueOf(conditional.falseValue());
            }
            return LATTICE.join(values.valueOf(conditional.trueValue()), values.valueOf(conditional.falseValue()));
        }
        return top(node);
    }

    @Override
    public Stamp intConstant(int value) {
        return IntegerStamp.create(32, value, value);
    }

    @Override
    public Stamp stored(ResolvedJavaField field, Stamp value) {
        JavaKind kind = field.getJavaKind();
        if (kind.getStackKind() == kind) {
            /* int, long, float, double and objects are loaded as they were stored. */
            return value;
        }
        /*
         * A boolean, byte, short or char field keeps only the low bits of the int stored, so the
         * value is known only if it already fits.
         */
        if (value instanceof IntegerStamp stored && stored.getBits() == 32) {
            long min = kind == JavaKind.Boolean || kind == JavaKind.Char ? 0 : kind.getMinValue();
            long max = kind == JavaKind.Boolean ? 1 : kind.getMaxValue();
            if (stored.lowerBound() >= min && stored.upperBound() <= max) {
                return value;
            }
        }
        return null;
    }

    @Override
    public TriState evaluate(LogicNode condition, Values<Stamp> values) {
        if (condition instanceof BinaryOpLogicNode binary) {
            return binary.tryFold(values.valueOf(binary.getX()), values.valueOf(binary.getY()));
        }
        if (condition instanceof UnaryOpLogicNode unary) {
            return unary.tryFold(values.valueOf(unary.getValue()));
        }
        return TriState.UNKNOWN;
    }

    @Override
    public void refine(LogicNode condition, boolean outcome, Refiner<Stamp> refiner) {
        /* The compiler's methods take whether the condition is false, so they get !outcome. */
        if (condition instanceof BinaryOpLogicNode binary) {
            ValueNode x = binary.getX();
            ValueNode y = binary.getY();
            Stamp xValue = refiner.valueOf(x);
            Stamp yValue = refiner.valueOf(y);
            if (!x.isConstant()) {
                Stamp narrowedX = binary.getSucceedingStampForX(!outcome, xValue, yValue);
                if (narrowedX != null && !refiner.narrow(x, narrowedX)) {
                    return;
                }
            }
            if (!y.isConstant()) {
                Stamp narrowedY = binary.getSucceedingStampForY(!outcome, xValue, yValue);
                if (narrowedY != null) {
                    refiner.narrow(y, narrowedY);
                }
            }
        } else if (condition instanceof UnaryOpLogicNode unary) {
            Stamp narrowed = unary.getSucceedingStampForValue(!outcome);
            if (narrowed != null) {
                refiner.narrow(unary.getValue(), narrowed);
            }
        }
    }

    @Override
    public void refine(SwitchNode switchNode, AbstractBeginNode successor, Refiner<Stamp> refiner) {
        if (!(switchNode instanceof IntegerSwitchNode integerSwitch) || successor == integerSwitch.defaultSuccessor()) {
            /* The default successor gets every value that is not a key: nothing to narrow. */
            return;
        }
        Stamp keys = null;
        for (int i = 0; i < integerSwitch.keyCount(); i++) {
            if (integerSwitch.keySuccessor(i) == successor) {
                Stamp key = StampFactory.forConstant(integerSwitch.keyAt(i));
                keys = keys == null ? key : LATTICE.join(keys, key);
            }
        }
        if (keys != null) {
            refiner.narrow(integerSwitch.value(), keys);
        }
    }

    /**
     * Stamps as a {@link Lattice}. Stamps of different kinds never meet in a correct analysis, since
     * a node's values all come from its own kind; if they do anyway, the operations fall back to
     * results that stay sound.
     */
    static final class StampLattice implements Lattice<Stamp> {

        @Override
        public boolean isBottom(Stamp value) {
            return value.isEmpty();
        }

        @Override
        public boolean leq(Stamp a, Stamp b) {
            if (a.isEmpty()) {
                return true;
            }
            /*
             * Graal's meet over-approximates the union, so if adding a to b gives b back, b already
             * allows everything a allows.
             */
            return a.isCompatible(b) && b.meet(a).equals(b);
        }

        @Override
        public Stamp join(Stamp a, Stamp b) {
            if (a.isEmpty()) {
                return b;
            } else if (b.isEmpty()) {
                return a;
            } else if (!a.isCompatible(b)) {
                return a.unrestricted();
            }
            return a.meet(b);
        }

        @Override
        public Stamp meet(Stamp a, Stamp b) {
            if (!a.isCompatible(b)) {
                /* Keep a: dropping what b says is always sound. */
                return a;
            }
            Stamp met = a.join(b);
            if (met.isEmpty() && !a.isEmpty() && !b.isEmpty() && a instanceof AbstractObjectStamp x && b instanceof AbstractObjectStamp y && (excludesArrays(x, y) || excludesArrays(y, x))) {
                /*
                 * Graal's join takes "always an array" and an interface type to allow nothing, but
                 * arrays implement Cloneable and Serializable: a value checked to be Cloneable and
                 * then cast to an array is an array. Keep a, which is sound.
                 */
                return a;
            }
            return met;
        }

        /** Whether {@code array} is always an array and {@code other}'s type is an interface. */
        private static boolean excludesArrays(AbstractObjectStamp array, AbstractObjectStamp other) {
            return array.isAlwaysArray() && other.type() != null && other.type().isInterface();
        }

        @Override
        public Stamp widen(Stamp previous, Stamp next, WideningThresholds thresholds) {
            Stamp joined = join(previous, next);
            if (previous.isEmpty() || leq(joined, previous)) {
                return joined;
            }
            if (previous instanceof IntegerStamp before && joined instanceof IntegerStamp after) {
                /*
                 * A bound that grew jumps to the next constant of the method, or to the end of the
                 * range. The joined stamp's bit masks are dropped then: they would pull the bound
                 * back (a mayBeSet of 0b11 caps the upper bound at 3), so it would grow by one bit
                 * per round instead. When only the masks grew, they are kept: they can change only
                 * a fixed number of times.
                 */
                int bits = after.getBits();
                long lower = after.lowerBound();
                if (lower < before.lowerBound()) {
                    lower = thresholds.below(lower, CodeUtil.minValue(bits));
                }
                long upper = after.upperBound();
                if (upper > before.upperBound()) {
                    upper = thresholds.above(upper, CodeUtil.maxValue(bits));
                }
                if (lower == after.lowerBound() && upper == after.upperBound()) {
                    return after;
                }
                return IntegerStamp.create(bits, lower, upper);
            }
            if (joined instanceof FloatStamp) {
                return joined.unrestricted();
            }
            /* Object and pointer stamps have finitely many values, so joining alone stops. */
            return joined;
        }
    }
}
