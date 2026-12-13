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
package com.oracle.svm.hosted.sideeffects;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Collectors;

import com.oracle.svm.core.graal.nodes.ThrowBytecodeExceptionNode;
import com.oracle.svm.core.util.UserError;

import jdk.graal.compiler.debug.DebugContext;
import jdk.graal.compiler.graph.NodeSourcePosition;
import jdk.graal.compiler.nodes.AbstractBeginNode;
import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.FixedWithNextNode;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.extended.BytecodeExceptionNode;
import jdk.graal.compiler.nodes.extended.BytecodeExceptionNode.BytecodeExceptionKind;

/**
 * Measurement only, never sound: an oracle for checks. Runs right after Native Image's inliners,
 * before the calls are narrowed, and takes each named check to pass: its {@code If} goes, with the
 * exception path, and the passing path stays. The checks are the explicit ones of AOT code: an
 * {@code If} with a {@link BytecodeExceptionNode} on one side, or the
 * {@link ThrowBytecodeExceptionNode} that {@code RemoveUnwindPhase} turned it into (null, bounds,
 * cast and the other bytecode exceptions).
 * <p>
 * A check is named by the compiled method (as kills.txt names it), its place (the inlining it came
 * through, innermost first, as {@code method@bci}, the way the counts name places; it needs
 * {@code -H:+TrackNodeSourcePosition}) and its kind. Copies that unrolling or duplication made share
 * the place, so they all go. A site that folds nothing stops the build.
 * <p>
 * The list mode changes nothing: it writes every such check in the methods with the given name
 * prefixes to checks.txt, to name the sites.
 */
final class CheckOraclePhase extends TimedPhase {

    /** A check: the compiled method, its place and its kind. */
    record Site(String method, String place, String kind) {
    }

    /** A listed check: how many copies the graphs had, and the source lines of its place. */
    private record Listed(AtomicInteger copies, String lines) {
    }

    /** The sites to fold: per method, each as place and kind, tab-separated (an array access has a null and a bounds check at one place). */
    private final Map<String, Set<String>> sites;
    private final List<String> listPrefixes;
    private final Map<Site, AtomicInteger> folded = new ConcurrentHashMap<>();
    /** The kinds of the checks seen at each place of the methods with sites: method and place, tab-separated. */
    private final Map<String, Set<String>> seen = new ConcurrentHashMap<>();
    private final Map<Site, Listed> listed = new ConcurrentHashMap<>();

    /**
     * @param sitesFile the sites, one per line: method, place and kind, tab-separated (more columns
     *            are comments); empty for none
     * @param listPrefixes list the checks of methods whose names start with these; none if empty
     */
    CheckOraclePhase(StepTimes times, String sitesFile, List<String> listPrefixes) {
        super(times, "check oracle (measurement only, not sound)");
        this.sites = sitesFile.isEmpty() ? Map.of() : readSites(Path.of(sitesFile));
        this.listPrefixes = listPrefixes;
    }

    private static Map<String, Set<String>> readSites(Path file) {
        Map<String, Set<String>> read = new HashMap<>();
        try {
            for (String line : Files.readAllLines(file)) {
                if (line.isBlank() || line.startsWith("#")) {
                    continue;
                }
                String[] columns = line.split("\t");
                if (columns.length < 3) {
                    throw UserError.abort("CheckOracleSites %s: a line needs a method, a place and a kind: %s", file, line);
                }
                BytecodeExceptionKind.valueOf(columns[2]); // a kind that doesn't exist stops here
                if (!read.computeIfAbsent(columns[0], m -> new HashSet<>()).add(columns[1] + "\t" + columns[2])) {
                    throw UserError.abort("CheckOracleSites %s: a check named twice: %s", file, line);
                }
            }
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
        if (read.isEmpty()) {
            throw UserError.abort("CheckOracleSites %s names no check", file);
        }
        return read;
    }

    boolean folds() {
        return !sites.isEmpty();
    }

    @Override
    protected void runOn(StructuredGraph graph) {
        String method = Names.exportName(graph.method());
        Set<String> here = sites.get(method);
        boolean list = listPrefixes.stream().anyMatch(method::startsWith);
        if (here == null && !list) {
            return;
        }
        List<IfNode> fold = new ArrayList<>();
        List<AbstractBeginNode> passing = new ArrayList<>();
        for (IfNode ifNode : graph.getNodes(IfNode.TYPE)) {
            BytecodeExceptionKind onTrue = thrownBy(ifNode.trueSuccessor());
            BytecodeExceptionKind onFalse = thrownBy(ifNode.falseSuccessor());
            if ((onTrue == null) == (onFalse == null)) {
                continue; // not a check: no side throws, or both do
            }
            String kind = (onTrue != null ? onTrue : onFalse).name();
            AbstractBeginNode failing = onTrue != null ? ifNode.trueSuccessor() : ifNode.falseSuccessor();
            NodeSourcePosition position = ifNode.getNodeSourcePosition() != null ? ifNode.getNodeSourcePosition() : failing.next().getNodeSourcePosition();
            String place = place(position);
            if (list) {
                listed.computeIfAbsent(new Site(method, place, kind), s -> new Listed(new AtomicInteger(), lines(position))).copies().incrementAndGet();
            }
            if (here != null) {
                seen.computeIfAbsent(method + "\t" + place, k -> ConcurrentHashMap.newKeySet()).add(kind);
                if (here.contains(place + "\t" + kind)) {
                    fold.add(ifNode);
                    passing.add(onTrue != null ? ifNode.falseSuccessor() : ifNode.trueSuccessor());
                    folded.computeIfAbsent(new Site(method, place, kind), s -> new AtomicInteger()).incrementAndGet();
                }
            }
        }
        for (int i = 0; i < fold.size(); i++) {
            if (fold.get(i).isAlive()) {
                graph.removeSplitPropagate(fold.get(i), passing.get(i));
            }
        }
        if (!fold.isEmpty()) {
            graph.getDebug().dump(DebugContext.BASIC_LEVEL, graph, "After the check oracle");
        }
    }

    /** The exception a check's failing side throws, or null if the side doesn't start with one. */
    private static BytecodeExceptionKind thrownBy(AbstractBeginNode begin) {
        FixedNode node = begin.next();
        for (int step = 0; node != null && step < 4; step++) {
            if (node instanceof BytecodeExceptionNode exception) {
                return exception.getExceptionKind();
            }
            if (node instanceof ThrowBytecodeExceptionNode exception) {
                return exception.getExceptionKind();
            }
            if (!(node instanceof FixedWithNextNode withNext)) {
                return null;
            }
            node = withNext.next();
        }
        return null;
    }

    /** As the counts name a place: the inlining, innermost first, as method@bci; - without positions. */
    static String place(NodeSourcePosition position) {
        if (position == null) {
            return "-";
        }
        StringBuilder chain = new StringBuilder();
        for (NodeSourcePosition at = position; at != null; at = at.getCaller()) {
            chain.append(chain.length() == 0 ? "" : " < ").append(Names.readableName(at.getMethod())).append('@').append(at.getBCI());
        }
        return chain.toString();
    }

    /** The source lines of a place, innermost first, as file:line. */
    private static String lines(NodeSourcePosition position) {
        if (position == null) {
            return "-";
        }
        StringBuilder chain = new StringBuilder();
        for (NodeSourcePosition at = position; at != null; at = at.getCaller()) {
            StackTraceElement element = at.getMethod().asStackTraceElement(at.getBCI());
            chain.append(chain.length() == 0 ? "" : " < ").append(element.getFileName()).append(':').append(element.getLineNumber());
        }
        return chain.toString();
    }

    /**
     * Writes checks.txt (list mode) and oracle.txt (each site, with how many checks it folded), and
     * returns what is wrong with the sites: none folded nothing and none named a check of another
     * kind, if empty.
     */
    List<String> write(Path out) throws IOException {
        List<String> problems = new ArrayList<>();
        if (!listPrefixes.isEmpty()) {
            StringBuilder text = new StringBuilder("# method\tplace (the inlining, innermost first)\tkind\tcopies in the graph\tsource lines of the place\n");
            new TreeMap<>(listed.entrySet().stream().collect(Collectors.toMap(e -> e.getKey().method() + "\t" + e.getKey().place() + "\t" + e.getKey().kind(),
                            e -> e.getValue().copies().get() + "\t" + e.getValue().lines())))
                            .forEach((key, value) -> text.append(key).append('\t').append(value).append('\n'));
            Files.writeString(out.resolve("checks.txt"), text);
        }
        if (!sites.isEmpty()) {
            StringBuilder text = new StringBuilder("# method\tplace\tkind\tchecks folded (copies included)\n");
            new TreeMap<>(sites).forEach((method, checks) -> new TreeSet<>(checks).forEach(check -> {
                String place = check.substring(0, check.indexOf('\t'));
                String kind = check.substring(check.indexOf('\t') + 1);
                AtomicInteger count = folded.get(new Site(method, place, kind));
                text.append(method).append('\t').append(check).append('\t').append(count == null ? 0 : count.get()).append('\n');
                if (count == null) {
                    Set<String> kinds = seen.get(method + "\t" + place);
                    problems.add("folded nothing: " + method + " " + place + " " + kind + (kinds == null ? " (no check at that place)" : " (checks there: " + new TreeSet<>(kinds) + ")"));
                }
            }));
            Files.writeString(out.resolve("oracle.txt"), text);
        }
        return problems;
    }

    /** For timings.txt. */
    String summary() {
        int checks = folded.values().stream().mapToInt(AtomicInteger::get).sum();
        int named = sites.values().stream().mapToInt(Set::size).sum();
        return String.format("check oracle, never sound: %d sites named, %d checks folded%s", named, checks,
                        listPrefixes.isEmpty() ? "" : String.format("; %d checks listed", listed.size()));
    }
}
