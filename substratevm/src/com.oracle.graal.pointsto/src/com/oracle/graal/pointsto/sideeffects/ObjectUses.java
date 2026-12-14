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

import java.util.ArrayDeque;
import java.util.HashSet;
import java.util.Set;
import java.util.function.Predicate;

import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.VirtualState;
import jdk.graal.compiler.nodes.extended.GetClassNode;
import jdk.graal.compiler.nodes.extended.LoadHubNode;
import jdk.graal.compiler.nodes.extended.LoadHubOrNullNode;
import jdk.graal.compiler.nodes.java.AccessFieldNode;
import jdk.graal.compiler.nodes.java.AccessIndexedNode;
import jdk.graal.compiler.nodes.java.AccessMonitorNode;
import jdk.graal.compiler.nodes.java.MethodCallTargetNode;
import jdk.graal.compiler.nodes.java.StoreFieldNode;
import jdk.graal.compiler.nodes.java.StoreIndexedNode;
import jdk.graal.compiler.nodes.spi.LimitedValueProxy;
import jdk.graal.compiler.nodes.type.StampTool;
import jdk.graal.compiler.nodes.util.GraphUtil;
import jdk.vm.ci.meta.JavaKind;
import jdk.vm.ci.meta.ResolvedJavaType;

/**
 * Finds the uses through which an object in a graph (a method's receiver, or an object the graph
 * allocates) may become visible to other code. Used for the receivers of methods
 * ({@link SideEffectSummaries}) and for objects allocated before a call
 * ({@code ApplySideEffectAnalysisPhase}).
 * <p>
 * The walk starts at the object and follows its aliases: proxies of it, and the result of a call on
 * it if the result's type allows it to be the object (a method may return its receiver, as
 * {@code fillInStackTrace()} does). Only the object itself and its proxies count as the object for
 * a call or for a store into its own fields; a call result that may be the object does not.
 * <p>
 * A use that never lets other code see the object:
 * <ul>
 * <li>a frame state (or what escape analysis adds to one), a comparison or type check, a hub load;</li>
 * <li>a field or array element read or written <em>in</em> the object;</li>
 * <li>the object stored into one of its own fields ({@code cause = this});</li>
 * <li>a lock or unlock of the object;</li>
 * <li>a call with the object as its receiver and as no other argument, if
 * {@link Visitor#callOn} says the callee keeps it unpublished.</li>
 * </ul>
 * Every other use is reported to {@link Visitor#escape}, returning it included. The walk is
 * flow-insensitive: it says where, not when; the caller decides what a use means.
 */
public final class ObjectUses {

    private ObjectUses() {
    }

    /** What the walk reports. */
    public interface Visitor {
        /**
         * A call with the object (itself or a proxy of it) as its receiver and nowhere else among
         * its arguments. Returns whether the callee keeps the object unpublished; if not, the call
         * is reported as an escape.
         */
        boolean callOn(MethodCallTargetNode target);

        /** A use that may let other code see the object: a store elsewhere, an argument, a return, a merge, anything not listed. */
        void escape(Node use, ValueNode alias);
    }

    /**
     * Walks the uses of {@code object} and of its aliases. {@code mayBe} tells whether a call result
     * of a type may be the object (null type: unknown, so it may).
     */
    public static void walk(ValueNode object, Predicate<ResolvedJavaType> mayBe, Visitor visitor) {
        Set<Node> seen = new HashSet<>();
        ArrayDeque<ValueNode> work = new ArrayDeque<>();
        seen.add(object);
        work.add(object);
        while (!work.isEmpty()) {
            ValueNode alias = work.poll();
            boolean itself = GraphUtil.unproxify(alias) == object;
            for (Node use : alias.usages().snapshot()) {
                if (use instanceof LimitedValueProxy proxy && proxy.getOriginalNode() == alias && use instanceof ValueNode proxied) {
                    if (seen.add(proxied)) {
                        work.add(proxied);
                    }
                } else if (use instanceof MethodCallTargetNode target && itself && isOnlyReceiver(target, alias)) {
                    if (!visitor.callOn(target)) {
                        visitor.escape(use, alias);
                    } else if (target.invoke() != null && target.invoke().asNode() instanceof ValueNode result && result.getStackKind() == JavaKind.Object &&
                                    mayBe.test(StampTool.typeOrNull(result)) && seen.add(result)) {
                        work.add(result);
                    }
                } else if (!harmless(use, alias, object)) {
                    visitor.escape(use, alias);
                }
            }
        }
    }

    /** Whether {@code alias} is the call's receiver and none of its other arguments. */
    private static boolean isOnlyReceiver(MethodCallTargetNode target, ValueNode alias) {
        if (!target.invokeKind().hasReceiver() || target.arguments().isEmpty() || target.arguments().get(0) != alias) {
            return false;
        }
        for (int i = 1; i < target.arguments().size(); i++) {
            if (target.arguments().get(i) == alias) {
                return false;
            }
        }
        return true;
    }

    /** A use that can't let other code see the object; see the class comment. */
    private static boolean harmless(Node use, ValueNode alias, ValueNode object) {
        if (use instanceof VirtualState || use instanceof LogicNode || use instanceof LoadHubNode || use instanceof LoadHubOrNullNode || use instanceof GetClassNode) {
            return true;
        }
        if (use instanceof StoreFieldNode store && store.value() == alias) {
            // Only into the object's own field.
            return store.object() != null && GraphUtil.unproxify(store.object()) == object;
        }
        if (use instanceof AccessFieldNode access) {
            return access.object() == alias;
        }
        if (use instanceof StoreIndexedNode store && store.value() == alias) {
            return false;
        }
        if (use instanceof AccessIndexedNode access) {
            return access.array() == alias;
        }
        if (use instanceof AccessMonitorNode monitor) {
            return monitor.object() == alias;
        }
        return false;
    }

    /**
     * For a method's receiver: whether a call result of {@code type} may be the receiver, whose
     * class is {@code declaring} or a subclass of it. Two unrelated classes (neither an interface)
     * have no common subclass.
     */
    public static boolean mayBeReceiver(ResolvedJavaType declaring, ResolvedJavaType type) {
        return type == null || type.isInterface() || declaring.isInterface() || type.isAssignableFrom(declaring) || declaring.isAssignableFrom(type);
    }
}
