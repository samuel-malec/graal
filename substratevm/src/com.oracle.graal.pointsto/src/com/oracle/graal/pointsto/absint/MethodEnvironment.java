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

import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.ParameterNode;

/**
 * What a method's surroundings tell {@link MethodAnalysis}: the values its parameters arrive with
 * and the values its calls return. {@code null} means nothing is known beyond the node's own
 * {@linkplain ValueSemantics#top top}, which is always sound.
 * <p>
 * Within one method nothing is known, which is {@link #unknown()}. The analysis across methods
 * provides the values the callers pass and the callees return.
 */
public interface MethodEnvironment<V> {

    /** The value {@code parameter} has when the method starts, or {@code null} if unknown. */
    default V parameter(ParameterNode parameter) {
        return null;
    }

    /** The value {@code invoke} returns, or {@code null} if unknown. */
    default V invokeResult(Invoke invoke) {
        return null;
    }

    /**
     * Whether {@code invoke} can return normally: false if no method it can call ever does. This is
     * how a void call that never returns stops its caller; for a call with a value, a bottom
     * {@link #invokeResult} says the same.
     */
    default boolean invokeReturns(Invoke invoke) {
        return true;
    }

    /** Knows nothing: every parameter and call result is just its node's top. */
    static <V> MethodEnvironment<V> unknown() {
        return new MethodEnvironment<>() {
        };
    }
}
