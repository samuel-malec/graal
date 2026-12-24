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

import java.util.HashMap;
import java.util.Map;

import jdk.vm.ci.meta.ResolvedJavaField;

/**
 * Facts on the fields of a method's parameters: what {@code p.f} holds, where {@code p} is a
 * parameter ({@code this} included) and {@code f} an instance field that can have facts
 * ({@link MethodEnvironment#tracksField}). A fact is set by a store {@code p.f = v} in the method,
 * or at the method's entry by every caller passing one, and it holds until something may write
 * {@code f}: a call whose kill set says so, a store to {@code f} through any object, or an action
 * that may order this thread with another, after which every fact goes.
 * <p>
 * A map of facts is immutable; the operations make new ones. A key that is missing means nothing is
 * known about that field.
 */
public final class FieldFacts {

    private FieldFacts() {
    }

    /** The field {@code field} of the parameter with index {@code parameter} (the receiver is 0). */
    public record Key(int parameter, ResolvedJavaField field) {
        @Override
        public String toString() {
            return "p" + parameter + "." + field.getName();
        }
    }

    /**
     * What the field holds, and, if it holds an array, the range of that array's length (null if
     * unknown). The length is about the array the field holds, so it stays true as long as the value
     * does.
     */
    public record Fact<V>(V value, V length) {
        @Override
        public String toString() {
            return length == null ? String.valueOf(value) : value + " length " + length;
        }
    }

    /** Where the paths of {@code a} and {@code b} meet: only the keys both know, joined. */
    static <V> Map<Key, Fact<V>> join(Lattice<V> lattice, Map<Key, Fact<V>> a, Map<Key, Fact<V>> b) {
        if (a.isEmpty() || b.isEmpty()) {
            return Map.of();
        }
        if (a.equals(b)) {
            return a;
        }
        Map<Key, Fact<V>> joined = new HashMap<>();
        for (Map.Entry<Key, Fact<V>> entry : a.entrySet()) {
            Fact<V> other = b.get(entry.getKey());
            if (other != null) {
                Fact<V> fact = entry.getValue();
                V length = fact.length() == null || other.length() == null ? null : lattice.join(fact.length(), other.length());
                joined.put(entry.getKey(), new Fact<>(lattice.join(fact.value(), other.value()), length));
            }
        }
        return Map.copyOf(joined);
    }

    /** Whether {@code a} says at least what {@code b} says: every fact of {@code b} is in {@code a}, as narrow or narrower. */
    static <V> boolean leq(Lattice<V> lattice, Map<Key, Fact<V>> a, Map<Key, Fact<V>> b) {
        for (Map.Entry<Key, Fact<V>> entry : b.entrySet()) {
            Fact<V> fact = a.get(entry.getKey());
            if (fact == null || !lattice.leq(fact.value(), entry.getValue().value())) {
                return false;
            }
            V length = entry.getValue().length();
            if (length != null && (fact.length() == null || !lattice.leq(fact.length(), length))) {
                return false;
            }
        }
        return true;
    }

    /** {@link Lattice#widen} on each key both know; the others go. */
    static <V> Map<Key, Fact<V>> widen(Lattice<V> lattice, Map<Key, Fact<V>> previous, Map<Key, Fact<V>> next, WideningThresholds thresholds) {
        if (previous.isEmpty() || next.isEmpty()) {
            return Map.of();
        }
        Map<Key, Fact<V>> widened = new HashMap<>();
        for (Map.Entry<Key, Fact<V>> entry : previous.entrySet()) {
            Fact<V> other = next.get(entry.getKey());
            if (other != null) {
                Fact<V> fact = entry.getValue();
                V length = fact.length() == null || other.length() == null ? null : lattice.widen(fact.length(), other.length(), thresholds);
                widened.put(entry.getKey(), new Fact<>(lattice.widen(fact.value(), other.value(), thresholds), length));
            }
        }
        return Map.copyOf(widened);
    }

    /** What both say, where both are sound: every key either knows, met where both do. */
    static <V> Map<Key, Fact<V>> meet(Lattice<V> lattice, Map<Key, Fact<V>> a, Map<Key, Fact<V>> b) {
        if (b.isEmpty()) {
            return a;
        }
        if (a.isEmpty()) {
            return b;
        }
        Map<Key, Fact<V>> met = new HashMap<>(a);
        for (Map.Entry<Key, Fact<V>> entry : b.entrySet()) {
            Fact<V> fact = met.get(entry.getKey());
            Fact<V> other = entry.getValue();
            if (fact == null) {
                met.put(entry.getKey(), other);
            } else {
                V length = fact.length() == null ? other.length() : other.length() == null ? fact.length() : lattice.meet(fact.length(), other.length());
                met.put(entry.getKey(), new Fact<>(lattice.meet(fact.value(), other.value()), length));
            }
        }
        return Map.copyOf(met);
    }
}
