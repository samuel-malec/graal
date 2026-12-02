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

import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import org.graalvm.word.LocationIdentity;

import com.oracle.graal.pointsto.meta.AnalysisField;
import com.oracle.graal.pointsto.meta.AnalysisType;

import jdk.graal.compiler.bytecode.BytecodeStream;
import jdk.graal.compiler.bytecode.Bytecodes;
import jdk.vm.ci.meta.JavaKind;
import jdk.vm.ci.meta.JavaType;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.ResolvedJavaMethod;
import jdk.vm.ci.meta.ResolvedJavaType;
import jdk.vm.ci.meta.Signature;

/**
 * Names for methods, fields, array kinds and other locations that are the same in every build, as
 * {@code kills.txt} writes them; the kill sets list each method's locations in the order of these
 * names. A hidden class (a lambda's, for one) is named by a hash of its code instead of the address
 * the JVM gave it: a class of the analysis is hashed when a field or method names it first, and every
 * hidden class by {@link #nameHiddenClasses}.
 */
final class StableNames {

    private StableNames() {
    }

    /**
     * A hidden class's address in its name, Foo$$Lambda/0x00000000a455d0c8, or .0x... in a descriptor.
     */
    private static final Pattern HIDDEN_ADDRESS = Pattern.compile("(?<=[./])0x[0-9a-f]{8,16}");

    /**
     * Each hidden class's address, and what it is named instead.
     */
    private static final Map<String, String> HIDDEN = new ConcurrentHashMap<>();

    /** Forgets the names of an earlier build. */
    static void forget() {
        HIDDEN.clear();
    }

    /**
     * Names every hidden class by a hash of its code, which is the same in every run. Call before
     * naming methods: a descriptor may name any hidden class.
     */
    static void nameHiddenClasses(Collection<AnalysisType> types) {
        for (AnalysisType type : types) {
            Matcher address = HIDDEN_ADDRESS.matcher(type.toJavaName(true));
            if (address.find()) {
                HIDDEN.computeIfAbsent(address.group(), a -> contentHash(type.getWrapped()));
            }
        }
    }

    /**
     * A name as the JVM gives it, with each hidden class's address replaced: see {@link #nameHiddenClasses}.
     */
    static String stable(String name) {
        if (HIDDEN.isEmpty() || !name.contains("0x")) {
            return name;
        }
        Matcher address = HIDDEN_ADDRESS.matcher(name);
        StringBuilder named = new StringBuilder();
        while (address.find()) {
            address.appendReplacement(named, Matcher.quoteReplacement(HIDDEN.getOrDefault(address.group(), address.group())));
        }
        return address.appendTail(named).toString();
    }

    /**
     * What a class is, as 16 hex digits: see {@link #nameHiddenClasses}.
     */
    private static String contentHash(ResolvedJavaType type) {
        StringBuilder what = new StringBuilder();
        for (ResolvedJavaType i : type.getInterfaces()) {
            what.append(i.toJavaName(true)).append(';');
        }
        List<ResolvedJavaMethod> methods = new ArrayList<>();
        try {
            methods.addAll(List.of(type.getDeclaredMethods(false)));
            methods.addAll(List.of(type.getDeclaredConstructors(false)));
        } catch (RuntimeException | LinkageError e) { // named by its interfaces alone, the same in every run
            what.append("\nmethods unreadable: ").append(e.getClass().getName());
        }
        methods.sort(Comparator.comparing(m -> m.getName() + m.getSignature().toMethodDescriptor()));
        for (ResolvedJavaMethod method : methods) {
            what.append('\n').append(method.getName()).append(method.getSignature().toMethodDescriptor());
            byte[] code = method.getCode();
            if (code == null) {
                continue;
            }
            what.append(' ').append(HexFormat.of().formatHex(code));
            for (BytecodeStream stream = new BytecodeStream(code); stream.currentBCI() < stream.endBCI(); stream.next()) {
                int opcode = stream.currentBC();
                if (opcode == Bytecodes.INVOKEVIRTUAL || opcode == Bytecodes.INVOKESPECIAL || opcode == Bytecodes.INVOKESTATIC
                        || opcode == Bytecodes.INVOKEINTERFACE || opcode == Bytecodes.INVOKEDYNAMIC) {
                    int cpi = opcode == Bytecodes.INVOKEDYNAMIC ? stream.readCPI4() : stream.readCPI();
                    what.append(' ').append(method.getConstantPool().lookupMethod(cpi, opcode, method).format("%H.%n(%P)%R"));
                }
            }
        }
        // A hidden class another one names doesn't make it differ from run to run.
        String text = HIDDEN_ADDRESS.matcher(what).replaceAll("hidden");
        try {
            return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(text.getBytes(StandardCharsets.UTF_8))).substring(0, 16);
        } catch (NoSuchAlgorithmException e) {
            throw new IllegalStateException(e);
        }
    }

    /**
     * A method's class and name.
     */
    static String methodName(ResolvedJavaMethod method) {
        return typeName(method.getDeclaringClass()) + "." + method.getName();
    }

    /**
     * A class's name: see {@link #nameHiddenClasses}. A hidden class of the analysis is hashed here
     * if it has not been yet.
     */
    static String typeName(ResolvedJavaType type) {
        String name = type.toJavaName(true);
        if (type instanceof AnalysisType analysisType && name.contains("0x")) {
            Matcher address = HIDDEN_ADDRESS.matcher(name);
            if (address.find()) {
                HIDDEN.computeIfAbsent(address.group(), a -> contentHash(analysisType.getWrapped()));
            }
        }
        return stable(name);
    }

    /**
     * An array element's location, by element kind: boolean[] and byte[] share one, and every reference array is Object[].
     */
    static String arrayPartition(JavaKind kind) {
        return switch (kind) {
            case Boolean, Byte -> "byte[]";
            case Object -> "Object[]";
            default -> kind.getJavaName() + "[]";
        };
    }

    /**
     * The name and the descriptor: what tells overloads apart. A hidden class of the analysis that
     * the descriptor names is hashed here if it has not been yet.
     */
    static String methodKey(ResolvedJavaMethod method) {
        if (method == null) { // an indirect call, as Native Image makes for a C function, names no method
            return "<indirect>";
        }
        Signature signature = method.getSignature();
        String descriptor = signature.toMethodDescriptor();
        if (descriptor.contains("0x")) {
            for (int i = 0; i < signature.getParameterCount(false); i++) {
                nameIfHidden(signature.getParameterType(i, null));
            }
            nameIfHidden(signature.getReturnType(null));
        }
        return methodName(method) + stable(descriptor);
    }

    /** Hashes a hidden class of the analysis, or the hidden class an array of the analysis holds, if it has not been yet. */
    private static void nameIfHidden(JavaType type) {
        if (type.getElementalType() instanceof AnalysisType element) {
            typeName(element);
        }
    }

    /**
     * A field's class and name.
     */
    static String fieldName(ResolvedJavaField field) {
        return typeName(field.getDeclaringClass()) + "." + field.getName();
    }

    /**
     * A location's name in {@code kills.txt}: a field's name, an array kind ({@code int[]}),
     * {@code init}, or {@code vm:} and the name of a VM location ({@code vm:TLAB.top}).
     */
    static String locationName(Object location) {
        if (location instanceof AnalysisField field) {
            return fieldName(field);
        }
        if (location instanceof JavaKind kind) {
            return arrayPartition(kind);
        }
        LocationIdentity identity = (LocationIdentity) location;
        return identity.isInit() ? "init" : "vm:" + identity;
    }
}
