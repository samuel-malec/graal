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
import java.util.List;

/**
 * The exception model's rules, and what the last kill sets made of them. A call that creates an
 * exception is {@code any} today: {@code Throwable.fillInStackTrace(int)} locks the exception and
 * walks the stack. While no other thread can see the exception, its lock orders nothing, and the
 * walk, read with what is known about its visitor, writes only the walker's own objects and the
 * exception. The model has three parts:
 * <ol>
 * <li>Methods that keep their receiver unpublished get a second kill set, for calls on an object
 * no other thread can see yet: there, locks of the receiver don't block. Every constructor call is
 * on such an object. See {@link UnpublishedCopies}.</li>
 * <li>The root method ({@code fillInStackTrace(int)}) gets its second kill set from a restricted
 * reach: the calls the {@link Cut}s allow, without the methods {@link #drops} names (they never
 * return). The reach may block only as {@link #allowed} says, and the root's receiver may go only
 * where {@link #rootEscapes} says; otherwise the root keeps {@code any}.</li>
 * <li>At compile time, a call on an object allocated in the same graph, not seen by other code
 * before the call, uses the second kill set.</li>
 * </ol>
 * Method names are as in {@code kills.txt}; each rule is a prefix.
 */
public final class ExceptionModel {

    /** From methods whose names start with {@code caller}, follow only callees whose names start with one of {@code allowed}. */
    public record Cut(String caller, List<String> allowed) {
    }

    /** A blocker the root's reach may have: in a method whose name starts with {@code method}, a reason that starts with {@code why}. */
    public record Allowed(String method, String why) {
    }

    final String root;
    final List<Cut> cuts;
    final List<String> drops;
    final List<Allowed> allowed;
    /** The kinds of use (as the facts name them) by which the root's receiver may leave the root; any other fails the check. */
    final List<String> rootEscapes;

    /** Whether exception-model.txt lists every candidate without a second kill set (names cost time). */
    volatile boolean detail;

    /** What the last kill sets made of the model: see {@link #summary}. */
    volatile int copies;
    volatile int constructors;
    volatile int constructorsWithCopy;
    volatile int reach;
    volatile String verdict = "not run";
    /** The root's reach and the candidates without a second kill set, for exception-model.txt. */
    final List<String> lines = new ArrayList<>();

    public ExceptionModel(String root, List<String> rootEscapes, List<Cut> cuts, List<String> drops, List<Allowed> allowed) {
        this.root = root;
        this.rootEscapes = List.copyOf(rootEscapes);
        this.cuts = List.copyOf(cuts);
        this.drops = List.copyOf(drops);
        this.allowed = List.copyOf(allowed);
    }

    /** Lists every candidate without a second kill set in {@link #lines}, not only how many there are of each kind. */
    public void listEveryCandidate(boolean on) {
        detail = on;
    }

    /** The root's simple name: what comes before the descriptor, after the class. */
    String rootSimpleName() {
        int open = root.indexOf('(');
        String name = open < 0 ? root : root.substring(0, open);
        return name.substring(name.lastIndexOf('.') + 1);
    }

    /** For timings.txt: how many second kill sets, and whether the root's reach passed its check. */
    public String summary() {
        return String.format("exception model: %d methods with a second kill set (%d of %d constructors); %s: %s", copies, constructorsWithCopy, constructors, root, verdict);
    }

    /** Whether the root's reach passed its check in the last kill sets. */
    public boolean rootPassed() {
        return verdict.startsWith("passed");
    }

    /** exception-model.txt: the root's reach with each method's blockers, then the candidates without a second kill set and why. */
    public List<String> lines() {
        synchronized (lines) {
            return List.copyOf(lines);
        }
    }
}
