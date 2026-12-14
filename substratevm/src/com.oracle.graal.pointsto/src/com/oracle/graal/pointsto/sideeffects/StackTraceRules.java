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

import java.util.List;

/**
 * Describes what is known about the code reachable from the method that fills in a stack trace
 * ({@code Throwable.fillInStackTrace(int)} in Native Image), beyond what the call graph shows.
 * <p>
 * The method locks its receiver and walks the stack, so its regular kill set is
 * {@link org.graalvm.word.LocationIdentity#any() any}. When it is called on an exception that no
 * other thread can reference yet, the lock cannot synchronize with another thread, and the stack
 * walk only writes the walker's own objects and the exception. {@link UnpublishedReceiverKillSets}
 * computes a second kill set for this case by following the method's callees with these rules:
 * <ul>
 * <li>a {@link Cut} restricts the callees of a method to those that can actually be called there
 * (for example, a virtual call whose receiver is known to be of a final class);</li>
 * <li>{@link #ignoredCallees} are never followed, because they do not return to the caller;</li>
 * <li>{@link #allowedEffects} are synchronizing effects known not to order the current thread with
 * another one;</li>
 * <li>{@link #receiverUses} are the only calls the receiver of {@link #method} may be passed to.</li>
 * </ul>
 * If the reachable code has any other effect that forces a kill set of {@code any}, the method gets
 * no second kill set. Methods are matched by prefixes of {@link SideEffectSummaries#methodKey}.
 */
public final class StackTraceRules {

    /**
     * From the methods whose keys start with {@code caller}, follow only the callees whose keys start
     * with one of {@code callees}.
     */
    public record Cut(String caller, List<String> callees) {
    }

    /**
     * An effect that does not force a kill set of {@code any}: in a method whose key starts with
     * {@code method}, an effect whose description (see {@link MethodSummary#killsAnyReasons}) starts
     * with {@code effect}.
     */
    public record AllowedEffect(String method, String effect) {
    }

    /** The key of the method that fills in a stack trace. */
    final String method;
    /** Prefixes of the calls (as {@code "call " + key}) that the receiver of {@link #method} may be passed to. */
    final List<String> receiverUses;
    final List<Cut> cuts;
    /** Prefixes of the keys of methods that are not followed because they never return. */
    final List<String> ignoredCallees;
    final List<AllowedEffect> allowedEffects;

    public StackTraceRules(String method, List<String> receiverUses, List<Cut> cuts, List<String> ignoredCallees, List<AllowedEffect> allowedEffects) {
        this.method = method;
        this.receiverUses = List.copyOf(receiverUses);
        this.cuts = List.copyOf(cuts);
        this.ignoredCallees = List.copyOf(ignoredCallees);
        this.allowedEffects = List.copyOf(allowedEffects);
    }

    /** The name of {@link #method} without its class and descriptor. */
    String methodName() {
        int open = method.indexOf('(');
        String name = open < 0 ? method : method.substring(0, open);
        return name.substring(name.lastIndexOf('.') + 1);
    }
}
