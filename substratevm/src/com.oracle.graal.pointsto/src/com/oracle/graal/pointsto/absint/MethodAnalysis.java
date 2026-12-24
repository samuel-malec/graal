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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.graalvm.collections.EconomicMap;
import org.graalvm.collections.EconomicSet;
import org.graalvm.collections.Equivalence;
import org.graalvm.collections.UnmodifiableEconomicMap;
import org.graalvm.collections.UnmodifiableMapCursor;
import org.graalvm.word.LocationIdentity;

import jdk.graal.compiler.core.common.cfg.CFGLoop;
import jdk.graal.compiler.core.common.type.VoidStamp;
import jdk.graal.compiler.debug.GraalError;
import jdk.graal.compiler.graph.Node;
import jdk.graal.compiler.graph.NodeMap;
import jdk.graal.compiler.graph.Position;
import jdk.graal.compiler.nodeinfo.InputType;
import jdk.graal.compiler.nodes.AbstractBeginNode;
import jdk.graal.compiler.nodes.AbstractEndNode;
import jdk.graal.compiler.nodes.AbstractFixedGuardNode;
import jdk.graal.compiler.nodes.AbstractMergeNode;
import jdk.graal.compiler.nodes.FieldLocationIdentity;
import jdk.graal.compiler.nodes.FixedNode;
import jdk.graal.compiler.nodes.IfNode;
import jdk.graal.compiler.nodes.Invoke;
import jdk.graal.compiler.nodes.LogicConstantNode;
import jdk.graal.compiler.nodes.LogicNegationNode;
import jdk.graal.compiler.nodes.LogicNode;
import jdk.graal.compiler.nodes.LoopBeginNode;
import jdk.graal.compiler.nodes.LoopEndNode;
import jdk.graal.compiler.nodes.NamedLocationIdentity;
import jdk.graal.compiler.nodes.NodeView;
import jdk.graal.compiler.nodes.ParameterNode;
import jdk.graal.compiler.nodes.PhiNode;
import jdk.graal.compiler.nodes.ReturnNode;
import jdk.graal.compiler.nodes.ShortCircuitOrNode;
import jdk.graal.compiler.nodes.StructuredGraph;
import jdk.graal.compiler.nodes.ValueNode;
import jdk.graal.compiler.nodes.ValuePhiNode;
import jdk.graal.compiler.nodes.WithExceptionNode;
import jdk.graal.compiler.nodes.cfg.ControlFlowGraph;
import jdk.graal.compiler.nodes.cfg.HIRBlock;
import jdk.graal.compiler.nodes.extended.SwitchNode;
import jdk.graal.compiler.nodes.java.AbstractNewArrayNode;
import jdk.graal.compiler.nodes.java.ArrayLengthNode;
import jdk.graal.compiler.nodes.java.LoadFieldNode;
import jdk.graal.compiler.nodes.java.NewArrayWithExceptionNode;
import jdk.graal.compiler.nodes.java.StoreFieldNode;
import jdk.graal.compiler.nodes.memory.MemoryKill;
import jdk.graal.compiler.nodes.spi.ValueProxy;
import jdk.graal.compiler.nodes.virtual.AllocatedObjectNode;
import jdk.graal.compiler.nodes.virtual.VirtualArrayNode;
import jdk.vm.ci.meta.ResolvedJavaField;
import jdk.vm.ci.meta.TriState;

/**
 * Abstract interpretation of one method's Graal IR, in the domain given by a
 * {@link ValueSemantics}.
 * <p>
 * The graph is in SSA form, so a value never changes once computed: what the analysis tracks is
 * one abstract value per node, plus what the conditions taken on a path say about values on that
 * path. That second part, the {@link State}, is what flows along the control flow. It survives
 * calls and stores unchanged, because they cannot change an SSA value. There is no heap model:
 * loads and calls get the values {@link MethodEnvironment} and the domain give them.
 * <p>
 * The blocks are visited in reverse postorder. Graal's loops are structured (every loop has a
 * {@link LoopBeginNode} header that dominates it), so the loop nest of the control flow graph
 * gives the iteration order directly. Each loop is iterated until its header's input stops
 * growing, joining for {@link AnalysisLimits#wideningDelay()} rounds and widening after that (to the
 * method's constants for {@link AnalysisLimits#thresholdWidenings()} rounds, then to the ends of
 * the ranges), and then narrowed for {@link AnalysisLimits#narrowingPasses()} passes. Inner loops are iterated to
 * their own fixpoint in every round of the outer loop.
 * <p>
 * The result is sound when the domain is: every block state, phi value and outcome over-
 * approximates what the method can do when its parameters and calls stay within what the
 * environment says. Narrowing keeps this, since applying sound transfer functions to an
 * over-approximation of the reachable states gives an over-approximation again. When the analysis
 * gives up (see {@link AnalysisLimits}), the result says nothing.
 */
public final class MethodAnalysis<V> {

    private final StructuredGraph graph;
    private final ValueSemantics<V> semantics;
    private final Lattice<V> lattice;
    private final MethodEnvironment<V> environment;
    private final AnalysisLimits limits;

    private ControlFlowGraph cfg;
    private WideningThresholds thresholds;
    /** Values of phis, fixed nodes and parameters: the nodes that are not computed from inputs. */
    private NodeMap<V> definitions;
    /** State at the start of each block, {@code null} where the block is unreachable. */
    private State<V>[] entryStates;
    /**
     * State at the end of each block, after its guards but before its last node's successors narrow
     * it. {@code null} where the end is unreachable or not reached yet in this round.
     */
    private State<V>[] exitStates;
    /** For blocks that end in an {@link IfNode}: the states going into its two successors. */
    private State<V>[] trueStates;
    private State<V>[] falseStates;
    /** For blocks that run but stop inside: the node after which nothing in the block runs. */
    private FixedNode[] stoppedAfter;

    private final EconomicMap<IfNode, TriState> outcomes = EconomicMap.create(Equivalence.IDENTITY);
    private final EconomicMap<ReturnNode, V> returns = EconomicMap.create(Equivalence.IDENTITY);
    private final EconomicMap<Node, List<V>> arguments = EconomicMap.create(Equivalence.IDENTITY);
    /** Per call, the facts on its arguments' fields, keyed by the callee's parameters; only calls that pass some. */
    private final EconomicMap<Node, Map<FieldFacts.Key, FieldFacts.Fact<V>>> argumentFields = EconomicMap.create(Equivalence.IDENTITY);
    /** The loads a field fact narrowed, with that fact; an array length of such a load gets the fact's length. */
    private final EconomicMap<ValueNode, FieldFacts.Fact<V>> loadFacts = EconomicMap.create(Equivalence.IDENTITY);

    private int blockVisits;
    private int maxBlockVisits;
    private int maxLoopRounds;

    public MethodAnalysis(StructuredGraph graph, ValueSemantics<V> semantics, MethodEnvironment<V> environment, AnalysisLimits limits) {
        this.graph = graph;
        this.semantics = semantics;
        this.lattice = semantics.lattice();
        this.environment = environment;
        this.limits = limits;
    }

    /** Runs the analysis. It can run only once. */
    @SuppressWarnings("unchecked")
    public MethodResult<V> run() {
        GraalError.guarantee(cfg == null, "the analysis of %s already ran", graph);
        cfg = ControlFlowGraph.newBuilder(graph).connectBlocks(true).computeLoops(true).computeDominators(true).build();
        thresholds = WideningThresholds.of(graph);
        definitions = new NodeMap<>(graph);
        int blockCount = cfg.getBlocks().length;
        entryStates = (State<V>[]) new State<?>[blockCount];
        exitStates = (State<V>[]) new State<?>[blockCount];
        trueStates = (State<V>[]) new State<?>[blockCount];
        falseStates = (State<V>[]) new State<?>[blockCount];
        stoppedAfter = new FixedNode[blockCount];
        maxBlockVisits = Math.max(1_000, limits.blockVisitsPerBlock() * blockCount);
        try {
            for (ParameterNode parameter : graph.getNodes(ParameterNode.TYPE)) {
                definitions.set(parameter, fromOutside(environment.parameter(parameter), semantics.top(parameter)));
            }
            processRegion(Arrays.asList(cfg.getBlocks()), null);
        } catch (GiveUp e) {
            return MethodResult.incomplete(cfg, e.getMessage(), blockVisits);
        }
        return new MethodResult<>(this);
    }

    /** Visits the blocks of a loop body, or of the whole method if {@code loop} is null, in order. */
    private void processRegion(List<HIRBlock> blocks, CFGLoop<HIRBlock> loop) {
        EconomicSet<CFGLoop<HIRBlock>> processed = EconomicSet.create(Equivalence.IDENTITY);
        for (HIRBlock block : blocks) {
            CFGLoop<HIRBlock> inner = childLoop(block, loop);
            if (inner == null) {
                processBlock(block, entryState(block));
            } else if (processed.add(inner)) {
                /* The header comes first in reverse postorder, so the whole loop is done here. */
                processLoop(inner);
            }
        }
    }

    /** The loop directly inside {@code loop} that contains {@code block}, or null if there is none. */
    private static CFGLoop<HIRBlock> childLoop(HIRBlock block, CFGLoop<HIRBlock> loop) {
        CFGLoop<HIRBlock> current = block.getLoop();
        if (current == loop) {
            return null;
        }
        while (current != null && current.getParent() != loop) {
            current = current.getParent();
        }
        GraalError.guarantee(current != null, "block %s is not inside loop %s", block, loop);
        return current;
    }

    /**
     * Iterates a loop until its header's input stops growing, then narrows it.
     * <p>
     * A loop inside another one is processed again, from scratch, in every round of the outer loop:
     * its values depend on the outer loop's, which change from round to round.
     */
    private void processLoop(CFGLoop<HIRBlock> loop) {
        HIRBlock header = loop.getHeader();
        LoopBeginNode loopBegin = (LoopBeginNode) header.getBeginNode();
        List<ValuePhiNode> phis = loopBegin.valuePhis().snapshot();
        List<HIRBlock> body = new ArrayList<>(loop.getBlocks());
        body.remove(header);
        body.sort(Comparator.comparingInt(HIRBlock::getId));

        /* Forget the previous round of an outer loop, so the back edges count as not reached yet. */
        for (HIRBlock block : loop.getBlocks()) {
            entryStates[block.getId()] = null;
            exitStates[block.getId()] = null;
        }

        LoopInput<V> current = loopInput(header, phis, false);
        if (current == null) {
            processBlock(header, null);
            processRegion(body, loop);
            return;
        }
        int rounds = 1;
        while (true) {
            processLoopRound(header, phis, current, body, loop);
            LoopInput<V> next = loopInput(header, phis, true);
            if (leq(next, current)) {
                break;
            }
            if (rounds >= limits.maxLoopRounds()) {
                throw new GiveUp("loop at " + loopBegin + " did not stabilise after " + rounds + " rounds");
            }
            current = rounds <= limits.wideningDelay() ? join(current, next) : widen(current, next, limits.thresholdsFor(rounds - limits.wideningDelay(), thresholds));
            rounds++;
        }
        for (int pass = 0; pass < limits.narrowingPasses(); pass++) {
            LoopInput<V> narrowed = meet(current, loopInput(header, phis, true));
            if (leq(current, narrowed)) {
                break;
            }
            current = narrowed;
            processLoopRound(header, phis, current, body, loop);
        }
        maxLoopRounds = Math.max(maxLoopRounds, rounds);
    }

    private void processLoopRound(HIRBlock header, List<ValuePhiNode> phis, LoopInput<V> input, List<HIRBlock> body, CFGLoop<HIRBlock> loop) {
        for (int i = 0; i < phis.size(); i++) {
            definitions.set(phis.get(i), input.phiValues.get(i));
        }
        processBlock(header, input.state);
        processRegion(body, loop);
    }

    /**
     * What flows into a loop header: from the forward entries only, or also from the back edges
     * reached in the current round. Null if nothing reaches the header.
     */
    private LoopInput<V> loopInput(HIRBlock header, List<ValuePhiNode> phis, boolean withBackEdges) {
        List<State<V>> states = new ArrayList<>();
        List<AbstractEndNode> ends = new ArrayList<>();
        for (int i = 0; i < header.getPredecessorCount(); i++) {
            HIRBlock predecessor = header.getPredecessorAt(i);
            FixedNode end = predecessor.getEndNode();
            if (end instanceof LoopEndNode && !withBackEdges) {
                continue;
            }
            State<V> state = exitStates[predecessor.getId()];
            if (state != null) {
                states.add(state);
                ends.add((AbstractEndNode) end);
            }
        }
        if (states.isEmpty()) {
            return null;
        }
        return new LoopInput<>(joinStates(states), phiValues(phis, states, ends));
    }

    private State<V> entryState(HIRBlock block) {
        if (block == cfg.getStartBlock()) {
            Map<FieldFacts.Key, FieldFacts.Fact<V>> atEntry = environment.fieldsAtEntry();
            return atEntry.isEmpty() ? State.empty() : new State<>(EconomicMap.emptyMap(), atEntry);
        }
        AbstractBeginNode begin = block.getBeginNode();
        GraalError.guarantee(!(begin instanceof LoopBeginNode), "loop header %s must be processed as a loop", block);
        if (begin instanceof AbstractMergeNode merge) {
            List<State<V>> states = new ArrayList<>();
            List<AbstractEndNode> ends = new ArrayList<>();
            for (int i = 0; i < block.getPredecessorCount(); i++) {
                HIRBlock predecessor = block.getPredecessorAt(i);
                State<V> state = edgeState(predecessor, block);
                if (state != null) {
                    states.add(state);
                    ends.add((AbstractEndNode) predecessor.getEndNode());
                }
            }
            if (states.isEmpty()) {
                return null;
            }
            List<ValuePhiNode> phis = merge.valuePhis().snapshot();
            List<V> values = phiValues(phis, states, ends);
            for (int i = 0; i < phis.size(); i++) {
                definitions.set(phis.get(i), values.get(i));
            }
            return joinStates(states);
        }
        GraalError.guarantee(block.getPredecessorCount() == 1, "block %s has %s predecessors but no merge", block, block.getPredecessorCount());
        return edgeState(block.getPredecessorAt(0), block);
    }

    /** The state on the edge from {@code predecessor} to {@code block}, or null if it is never taken. */
    private State<V> edgeState(HIRBlock predecessor, HIRBlock block) {
        int id = predecessor.getId();
        State<V> exit = exitStates[id];
        if (exit == null) {
            return null;
        }
        FixedNode end = predecessor.getEndNode();
        AbstractBeginNode begin = block.getBeginNode();
        if (end instanceof IfNode ifNode) {
            return ifNode.trueSuccessor() == begin ? trueStates[id] : falseStates[id];
        }
        if (end instanceof SwitchNode switchNode) {
            Evaluator evaluator = new Evaluator(exit);
            semantics.refine(switchNode, begin, evaluator);
            return evaluator.result();
        }
        if (end instanceof WithExceptionNode withException && begin == withException.next()) {
            /* Normal successor of a call that never returns normally. */
            if (withException instanceof Invoke invoke && !environment.invokeReturns(invoke)) {
                return null;
            }
            if (withException instanceof ValueNode value && hasValue(value)) {
                V result = definitions.get(value);
                if (result != null && lattice.isBottom(result)) {
                    return null;
                }
            }
        }
        return exit;
    }

    /** The values of phis after a merge: each phi gets the join of its inputs on the reached edges. */
    private List<V> phiValues(List<ValuePhiNode> phis, List<State<V>> states, List<AbstractEndNode> ends) {
        List<V> values = new ArrayList<>(phis.size());
        if (phis.isEmpty()) {
            return values;
        }
        List<Evaluator> evaluators = new ArrayList<>(states.size());
        for (State<V> state : states) {
            evaluators.add(new Evaluator(state));
        }
        /* All phis are computed before any is updated: on a back edge, a phi may use another phi. */
        for (ValuePhiNode phi : phis) {
            V value = semantics.bottom(phi);
            for (int i = 0; i < states.size(); i++) {
                value = lattice.join(value, evaluators.get(i).valueOf(phi.valueAt(ends.get(i))));
            }
            values.add(lattice.meet(value, semantics.top(phi)));
        }
        return values;
    }

    private void processBlock(HIRBlock block, State<V> entry) {
        if (++blockVisits > maxBlockVisits) {
            throw new GiveUp("more than " + maxBlockVisits + " block visits");
        }
        int id = block.getId();
        for (FixedNode node : block.getNodes()) {
            forgetRecords(node);
        }
        entryStates[id] = entry;
        trueStates[id] = null;
        falseStates[id] = null;
        stoppedAfter[id] = null;
        if (entry == null) {
            exitStates[id] = null;
            return;
        }
        Evaluator evaluator = new Evaluator(entry);
        for (FixedNode node : block.getNodes()) {
            if (node instanceof Invoke invoke && invoke.callTarget() != null) {
                List<V> values = new ArrayList<>();
                for (ValueNode argument : invoke.callTarget().arguments()) {
                    values.add(evaluator.valueOf(argument));
                }
                arguments.put(invoke.asNode(), values);
                Map<FieldFacts.Key, FieldFacts.Fact<V>> passed = evaluator.argumentFields(invoke);
                if (!passed.isEmpty()) {
                    argumentFields.put(invoke.asNode(), passed);
                }
            }
            if (node instanceof ValueNode value && !(node instanceof AbstractBeginNode) && hasValue(value)) {
                V result = withFieldFact(value, evaluateFixed(value, evaluator), evaluator);
                definitions.set(value, result);
                if (lattice.isBottom(result) && !(node instanceof WithExceptionNode)) {
                    /* The node never produces a value, so nothing after it in the block runs. */
                    evaluator.markInfeasible();
                    stoppedAfter[id] = node;
                    break;
                }
            }
            memoryEffect(node, evaluator);
            if (node instanceof Invoke invoke && !(node instanceof WithExceptionNode) && !environment.invokeReturns(invoke)) {
                /* The call never returns, so nothing after it in the block runs. */
                evaluator.markInfeasible();
                stoppedAfter[id] = node;
                break;
            }
            if (node instanceof AbstractFixedGuardNode guard) {
                evaluator.refine(guard.condition(), !guard.isNegated());
                if (evaluator.isInfeasible()) {
                    /* The guard always fails. */
                    stoppedAfter[id] = guard;
                    break;
                }
            }
            if (node instanceof ReturnNode returnNode && returnNode.result() != null) {
                returns.put(returnNode, evaluator.valueOf(returnNode.result()));
            }
        }
        State<V> exit = evaluator.result();
        exitStates[id] = exit;
        if (exit != null && block.getEndNode() instanceof IfNode ifNode) {
            Evaluator whenTrue = new Evaluator(exit);
            whenTrue.refine(ifNode.condition(), true);
            Evaluator whenFalse = new Evaluator(exit);
            whenFalse.refine(ifNode.condition(), false);
            trueStates[id] = whenTrue.result();
            falseStates[id] = whenFalse.result();
            TriState outcome = TriState.UNKNOWN;
            if (trueStates[id] == null && falseStates[id] != null) {
                outcome = TriState.FALSE;
            } else if (falseStates[id] == null && trueStates[id] != null) {
                outcome = TriState.TRUE;
            } else if (trueStates[id] == null && ifNode.predecessor() instanceof FixedNode before) {
                /* Neither side can be taken: the if itself never runs. */
                stoppedAfter[id] = before;
            }
            outcomes.put(ifNode, outcome);
        }
    }

    private void forgetRecords(FixedNode node) {
        if (node instanceof IfNode ifNode) {
            outcomes.removeKey(ifNode);
        } else if (node instanceof ReturnNode returnNode) {
            returns.removeKey(returnNode);
        } else if (node instanceof Invoke) {
            arguments.removeKey(node);
            argumentFields.removeKey(node);
        } else if (node instanceof LoadFieldNode load) {
            loadFacts.removeKey(load);
        }
    }

    /* Facts on the parameters' fields (FieldFacts). */

    /** {@code value}, the value of a fixed node, narrowed by what the field facts say about it. */
    private V withFieldFact(ValueNode node, V value, Evaluator evaluator) {
        if (node instanceof LoadFieldNode load && !load.isStatic()) {
            FieldFacts.Fact<V> fact = evaluator.fieldFact(load.object(), load.field());
            if (fact != null) {
                loadFacts.put(load, fact);
                return lattice.meet(value, fact.value());
            }
        } else if (node instanceof ArrayLengthNode arrayLength) {
            V length = lengthOf(arrayLength.array(), evaluator);
            if (length != null) {
                return lattice.meet(value, length);
            }
        }
        return value;
    }

    /**
     * The range of the length of the array {@code array} is, if known: an array allocated in this
     * method, or one loaded from a field with a fact. Null if unknown.
     */
    private V lengthOf(ValueNode array, Evaluator evaluator) {
        ValueNode base = original(array);
        if (base instanceof AbstractNewArrayNode newArray) {
            return evaluator.valueOf(newArray.length());
        }
        if (base instanceof NewArrayWithExceptionNode newArray) {
            /* Native Image's allocations have an exception edge. */
            return evaluator.valueOf(newArray.length());
        }
        if (base instanceof AllocatedObjectNode allocated && allocated.getVirtualObject() instanceof VirtualArrayNode virtualArray) {
            /* An allocation escape analysis made virtual, then committed: its length is fixed. */
            return semantics.intConstant(virtualArray.entryCount());
        }
        FieldFacts.Fact<V> fact = loadFacts.get(base);
        return fact == null ? null : fact.length();
    }

    /** The node {@code node} stands for, through Pi nodes and proxies, which have the same value. */
    private static ValueNode original(ValueNode node) {
        ValueNode current = node;
        while (current instanceof ValueProxy proxy) {
            current = proxy.getOriginalNode();
        }
        return current;
    }

    /**
     * What {@code node} does to the field facts: a store to a field sets the fact if it goes
     * through a parameter and drops every other fact on that field (any object may be that
     * parameter); a call drops the facts on the fields its kill set writes, all of them if it may
     * write anything; an access that orders memory (volatile, a lock, a fence) and any other write
     * the facts can't name drop all of them.
     */
    private void memoryEffect(FixedNode node, Evaluator evaluator) {
        if (node instanceof StoreFieldNode store) {
            if (store.ordersMemoryAccesses()) {
                evaluator.killAllFields();
                return;
            }
            ResolvedJavaField field = store.field();
            evaluator.killField(field);
            if (!store.isStatic() && environment.tracksField(field) && original(store.object()) instanceof ParameterNode parameter) {
                V stored = semantics.stored(field, evaluator.valueOf(store.value()));
                if (stored != null) {
                    evaluator.setFieldFact(new FieldFacts.Key(parameter.index(), field), new FieldFacts.Fact<>(stored, lengthOf(store.value(), evaluator)));
                }
            }
        } else if (node instanceof LoadFieldNode load) {
            if (load.ordersMemoryAccesses()) {
                evaluator.killAllFields();
            }
        } else if (node instanceof Invoke invoke) {
            if (!evaluator.hasFieldFacts()) {
                return;
            }
            Set<? extends ResolvedJavaField> writes = environment.invokeWrites(invoke);
            if (writes == null) {
                evaluator.killAllFields();
            } else {
                for (ResolvedJavaField field : writes) {
                    evaluator.killField(field);
                }
            }
        } else if (node instanceof AbstractBeginNode) {
            /* A begin after a call kills what the call does, which the call already took care of. */
            return;
        } else if (MemoryKill.isSingleMemoryKill(node)) {
            kill(MemoryKill.asSingleMemoryKill(node).getKilledLocationIdentity(), evaluator);
        } else if (MemoryKill.isMultiMemoryKill(node)) {
            for (LocationIdentity location : MemoryKill.asMultiMemoryKill(node).getKilledLocationIdentities()) {
                kill(location, evaluator);
            }
        }
    }

    private void kill(LocationIdentity location, Evaluator evaluator) {
        if (location.isInit() || location.equals(MemoryKill.NO_LOCATION) || NamedLocationIdentity.isArrayLocation(location)) {
            /* A new object, or array elements: no field of an existing object changes. */
            return;
        }
        if (location instanceof FieldLocationIdentity fieldLocation) {
            evaluator.killField(fieldLocation.getField());
        } else {
            evaluator.killAllFields();
        }
    }

    /**
     * A value the environment gives, limited to what the node's own stamp allows. The node's top goes
     * first in the meet, so a value of another kind (a call through a signature-polymorphic method,
     * for example) is dropped rather than trusted.
     */
    private V fromOutside(V given, V top) {
        return given == null ? top : lattice.meet(top, given);
    }

    private V evaluateFixed(ValueNode node, Evaluator evaluator) {
        V top = semantics.top(node);
        if (node instanceof Invoke invoke) {
            return fromOutside(environment.invokeResult(invoke), top);
        }
        V value;
        if (evaluator.hasBottomInput(node)) {
            value = semantics.bottom(node);
        } else {
            value = semantics.evaluate(node, evaluator);
        }
        return value == null ? top : lattice.meet(value, top);
    }

    private static boolean hasValue(ValueNode node) {
        return !(node.stamp(NodeView.DEFAULT) instanceof VoidStamp);
    }

    /**
     * The state where the given states' paths meet: a value stays narrowed only if it is narrowed in
     * every one of them, to the join of those values.
     */
    private State<V> joinStates(List<State<V>> states) {
        State<V> first = states.get(0);
        if (states.size() == 1) {
            return first;
        }
        Map<FieldFacts.Key, FieldFacts.Fact<V>> fields = first.fields;
        for (int i = 1; i < states.size(); i++) {
            fields = FieldFacts.join(lattice, fields, states.get(i).fields);
        }
        EconomicMap<ValueNode, V> joined = null;
        UnmodifiableMapCursor<ValueNode, V> cursor = first.narrowed.getEntries();
        outer: while (cursor.advance()) {
            ValueNode node = cursor.getKey();
            V value = cursor.getValue();
            for (int i = 1; i < states.size(); i++) {
                V other = states.get(i).narrowed.get(node);
                if (other == null) {
                    continue outer;
                }
                value = lattice.join(value, other);
            }
            if (joined == null) {
                joined = EconomicMap.create(Equivalence.IDENTITY);
            }
            joined.put(node, value);
        }
        return new State<>(joined == null ? EconomicMap.emptyMap() : joined, fields);
    }

    private boolean leq(LoopInput<V> a, LoopInput<V> b) {
        for (int i = 0; i < a.phiValues.size(); i++) {
            if (!lattice.leq(a.phiValues.get(i), b.phiValues.get(i))) {
                return false;
            }
        }
        UnmodifiableMapCursor<ValueNode, V> cursor = b.state.narrowed.getEntries();
        while (cursor.advance()) {
            V value = a.state.narrowed.get(cursor.getKey());
            if (value == null || !lattice.leq(value, cursor.getValue())) {
                return false;
            }
        }
        return FieldFacts.leq(lattice, a.state.fields, b.state.fields);
    }

    private LoopInput<V> join(LoopInput<V> a, LoopInput<V> b) {
        List<V> values = new ArrayList<>(a.phiValues.size());
        for (int i = 0; i < a.phiValues.size(); i++) {
            values.add(lattice.join(a.phiValues.get(i), b.phiValues.get(i)));
        }
        return new LoopInput<>(joinStates(List.of(a.state, b.state)), values);
    }

    private LoopInput<V> widen(LoopInput<V> a, LoopInput<V> b, WideningThresholds widenTo) {
        List<V> values = new ArrayList<>(a.phiValues.size());
        for (int i = 0; i < a.phiValues.size(); i++) {
            values.add(lattice.widen(a.phiValues.get(i), b.phiValues.get(i), widenTo));
        }
        EconomicMap<ValueNode, V> widened = null;
        UnmodifiableMapCursor<ValueNode, V> cursor = a.state.narrowed.getEntries();
        while (cursor.advance()) {
            V other = b.state.narrowed.get(cursor.getKey());
            if (other != null) {
                if (widened == null) {
                    widened = EconomicMap.create(Equivalence.IDENTITY);
                }
                widened.put(cursor.getKey(), lattice.widen(cursor.getValue(), other, widenTo));
            }
        }
        Map<FieldFacts.Key, FieldFacts.Fact<V>> fields = FieldFacts.widen(lattice, a.state.fields, b.state.fields, widenTo);
        return new LoopInput<>(new State<>(widened == null ? EconomicMap.emptyMap() : widened, fields), values);
    }

    /** What both {@code a} and {@code b} allow: used for narrowing, where both are sound. */
    private LoopInput<V> meet(LoopInput<V> a, LoopInput<V> b) {
        List<V> values = new ArrayList<>(a.phiValues.size());
        for (int i = 0; i < a.phiValues.size(); i++) {
            values.add(lattice.meet(a.phiValues.get(i), b.phiValues.get(i)));
        }
        EconomicMap<ValueNode, V> met = EconomicMap.create(Equivalence.IDENTITY, a.state.narrowed);
        UnmodifiableMapCursor<ValueNode, V> cursor = b.state.narrowed.getEntries();
        while (cursor.advance()) {
            V value = met.get(cursor.getKey());
            met.put(cursor.getKey(), value == null ? cursor.getValue() : lattice.meet(value, cursor.getValue()));
        }
        return new LoopInput<>(new State<>(met, FieldFacts.meet(lattice, a.state.fields, b.state.fields)), values);
    }

    /* Accessors for MethodResult. */

    ControlFlowGraph cfg() {
        return cfg;
    }

    boolean isReachable(HIRBlock block) {
        return entryStates[block.getId()] != null;
    }

    EconomicMap<IfNode, TriState> outcomes() {
        return outcomes;
    }

    EconomicMap<ReturnNode, V> returns() {
        return returns;
    }

    EconomicMap<Node, List<V>> arguments() {
        return arguments;
    }

    EconomicMap<Node, Map<FieldFacts.Key, FieldFacts.Fact<V>>> argumentFields() {
        return argumentFields;
    }

    EconomicMap<ValueNode, FieldFacts.Fact<V>> loadFacts() {
        return loadFacts;
    }

    Lattice<V> lattice() {
        return lattice;
    }

    ValueSemantics<V> semantics() {
        return semantics;
    }

    int blockVisits() {
        return blockVisits;
    }

    int maxLoopRounds() {
        return maxLoopRounds;
    }

    FixedNode stoppedAfter(HIRBlock block) {
        return stoppedAfter[block.getId()];
    }

    V valueAtEntry(ValueNode node, HIRBlock block) {
        State<V> entry = entryStates[block.getId()];
        return entry == null ? null : new Evaluator(entry).valueOf(node);
    }

    /**
     * What is known on one path: the values narrowed by the conditions and guards taken on it.
     * Never changed once built; narrowing makes a new one.
     */
    static final class State<V> {

        private static final State<?> EMPTY = new State<>(EconomicMap.emptyMap(), Map.of());

        final UnmodifiableEconomicMap<ValueNode, V> narrowed;
        /** The facts on the parameters' fields on this path ({@link FieldFacts}). */
        final Map<FieldFacts.Key, FieldFacts.Fact<V>> fields;

        State(UnmodifiableEconomicMap<ValueNode, V> narrowed, Map<FieldFacts.Key, FieldFacts.Fact<V>> fields) {
            this.narrowed = narrowed;
            this.fields = fields;
        }

        @SuppressWarnings("unchecked")
        static <V> State<V> empty() {
            return (State<V>) EMPTY;
        }
    }

    /** What flows into a loop header: the state and the values of the header's phis. */
    private record LoopInput<V>(State<V> state, List<V> phiValues) {
    }

    /** Thrown when the analysis gives up on the method. */
    private static final class GiveUp extends RuntimeException {
        private static final long serialVersionUID = 1L;

        GiveUp(String reason) {
            super(reason, null, false, false);
        }
    }

    /**
     * Evaluates values against one state, and narrows them. Nodes computed from inputs are evaluated
     * on demand, without recursion, and cached; the cache is dropped whenever a value is narrowed.
     */
    private final class Evaluator implements ValueSemantics.Refiner<V> {

        private final State<V> state;
        /** Copy of the state's narrowed values, made when the first value is narrowed. */
        private EconomicMap<ValueNode, V> narrowed;
        /** Copy of the state's field facts, made when the first one changes. */
        private Map<FieldFacts.Key, FieldFacts.Fact<V>> fields;
        private boolean infeasible;
        private final EconomicMap<ValueNode, V> cache = EconomicMap.create(Equivalence.IDENTITY);
        private final EconomicSet<ValueNode> inProgress = EconomicSet.create(Equivalence.IDENTITY);

        Evaluator(State<V> state) {
            this.state = state;
        }

        /** The state with everything narrowed so far, or null if the path cannot run. */
        State<V> result() {
            if (infeasible) {
                return null;
            }
            if (narrowed == null && fields == null) {
                return state;
            }
            return new State<>(narrowed != null ? narrowed : state.narrowed, fields != null ? Map.copyOf(fields) : state.fields);
        }

        private Map<FieldFacts.Key, FieldFacts.Fact<V>> fields() {
            return fields != null ? fields : state.fields;
        }

        boolean hasFieldFacts() {
            return !fields().isEmpty();
        }

        /** The fact on {@code object.field} if {@code object} is a parameter that has one, else null. */
        FieldFacts.Fact<V> fieldFact(ValueNode object, ResolvedJavaField field) {
            if (original(object) instanceof ParameterNode parameter) {
                return fields().get(new FieldFacts.Key(parameter.index(), field));
            }
            return null;
        }

        void setFieldFact(FieldFacts.Key key, FieldFacts.Fact<V> fact) {
            if (fields == null) {
                fields = new HashMap<>(state.fields);
            }
            fields.put(key, fact);
        }

        /** Drops the facts on {@code field}, whichever parameter they are on. */
        void killField(ResolvedJavaField field) {
            Map<FieldFacts.Key, FieldFacts.Fact<V>> current = fields();
            for (FieldFacts.Key key : current.keySet()) {
                if (key.field().equals(field)) {
                    if (fields == null) {
                        fields = new HashMap<>(state.fields);
                    }
                    fields.keySet().removeIf(k -> k.field().equals(field));
                    return;
                }
            }
        }

        void killAllFields() {
            if (!fields().isEmpty()) {
                fields = new HashMap<>();
            }
        }

        /**
         * The facts {@code invoke} passes on its arguments' fields, keyed by the callee's parameters:
         * those of the arguments that are parameters of this method.
         */
        Map<FieldFacts.Key, FieldFacts.Fact<V>> argumentFields(Invoke invoke) {
            Map<FieldFacts.Key, FieldFacts.Fact<V>> current = fields();
            if (current.isEmpty()) {
                return Map.of();
            }
            Map<FieldFacts.Key, FieldFacts.Fact<V>> passed = new HashMap<>();
            List<ValueNode> arguments = invoke.callTarget().arguments();
            for (int i = 0; i < arguments.size(); i++) {
                if (original(arguments.get(i)) instanceof ParameterNode parameter) {
                    for (Map.Entry<FieldFacts.Key, FieldFacts.Fact<V>> entry : current.entrySet()) {
                        if (entry.getKey().parameter() == parameter.index()) {
                            passed.put(new FieldFacts.Key(i, entry.getKey().field()), entry.getValue());
                        }
                    }
                }
            }
            return passed.isEmpty() ? Map.of() : Map.copyOf(passed);
        }

        boolean isInfeasible() {
            return infeasible;
        }

        void markInfeasible() {
            infeasible = true;
        }

        @Override
        public V valueOf(ValueNode node) {
            V known = lookup(node);
            if (known != null) {
                return known;
            }
            if (inProgress.contains(node)) {
                /* Floating nodes only form cycles through phis; this is a malformed graph. */
                return semantics.top(node);
            }
            return evaluateFloating(node);
        }

        /** The value of {@code node} if it needs no evaluation, else null. */
        private V lookup(ValueNode node) {
            V value = narrowed != null ? narrowed.get(node) : state.narrowed.get(node);
            if (value != null) {
                return value;
            }
            value = cache.get(node);
            if (value != null) {
                return value;
            }
            if (node instanceof PhiNode || node instanceof FixedNode || node instanceof ParameterNode) {
                /* Not computed yet, or not a value phi: nothing is known beyond the stamp. */
                V defined = definitions.get(node);
                return defined != null ? defined : semantics.top(node);
            }
            return null;
        }

        private V evaluateFloating(ValueNode root) {
            ArrayDeque<ValueNode> stack = new ArrayDeque<>();
            EconomicSet<LogicNode> expandedConditions = EconomicSet.create(Equivalence.IDENTITY);
            inProgress.add(root);
            stack.push(root);
            while (!stack.isEmpty()) {
                ValueNode node = stack.peek();
                if (pushInputs(node, stack, expandedConditions)) {
                    continue;
                }
                stack.pop();
                V value = hasBottomInput(node) ? semantics.bottom(node) : lattice.meet(semantics.evaluate(node, this), semantics.top(node));
                inProgress.remove(node);
                cache.put(node, value);
            }
            return cache.get(root);
        }

        /** Pushes the inputs of {@code node} that still need evaluating; returns whether there were any. */
        private boolean pushInputs(Node node, ArrayDeque<ValueNode> stack, EconomicSet<LogicNode> expandedConditions) {
            boolean pushed = false;
            for (Position position : node.inputPositions()) {
                InputType type = position.getInputType();
                if (type != InputType.Value && type != InputType.Condition) {
                    continue;
                }
                Node input = position.get(node);
                if (input instanceof LogicNode condition) {
                    if (expandedConditions.add(condition)) {
                        pushed |= pushInputs(condition, stack, expandedConditions);
                    }
                } else if (input instanceof ValueNode value && lookup(value) == null && !inProgress.contains(value)) {
                    inProgress.add(value);
                    stack.push(value);
                    pushed = true;
                }
            }
            return pushed;
        }

        /** Whether a value input of {@code node} allows nothing, so {@code node} is never reached. */
        boolean hasBottomInput(Node node) {
            for (Position position : node.inputPositions()) {
                if (position.getInputType() == InputType.Value && position.get(node) instanceof ValueNode value && lattice.isBottom(valueOf(value))) {
                    return true;
                }
            }
            return false;
        }

        @Override
        public TriState evaluate(LogicNode condition) {
            if (condition instanceof LogicConstantNode constant) {
                return TriState.get(constant.getValue());
            }
            if (condition instanceof LogicNegationNode negation) {
                return negate(evaluate(negation.getValue()), true);
            }
            if (condition instanceof ShortCircuitOrNode or) {
                TriState x = negate(evaluate(or.getX()), or.isXNegated());
                if (x.isTrue()) {
                    return TriState.TRUE;
                }
                TriState y = negate(evaluate(or.getY()), or.isYNegated());
                if (y.isTrue()) {
                    return TriState.TRUE;
                }
                return x.isFalse() && y.isFalse() ? TriState.FALSE : TriState.UNKNOWN;
            }
            if (hasBottomInput(condition)) {
                return TriState.UNKNOWN;
            }
            return semantics.evaluate(condition, this);
        }

        /** Narrows the values in this state, knowing that {@code condition} is {@code outcome}. */
        void refine(LogicNode condition, boolean outcome) {
            if (infeasible) {
                return;
            }
            if (hasBottomInput(condition)) {
                infeasible = true;
                return;
            }
            TriState known = evaluate(condition);
            if (known.isKnown()) {
                if (known.toBoolean() != outcome) {
                    infeasible = true;
                }
                return;
            }
            if (condition instanceof LogicNegationNode negation) {
                refine(negation.getValue(), !outcome);
            } else if (condition instanceof ShortCircuitOrNode or) {
                if (!outcome) {
                    /* Both sides are false. */
                    refine(or.getX(), or.isXNegated());
                    refine(or.getY(), or.isYNegated());
                } else if (negate(evaluate(or.getX()), or.isXNegated()).isFalse()) {
                    refine(or.getY(), !or.isYNegated());
                } else if (negate(evaluate(or.getY()), or.isYNegated()).isFalse()) {
                    refine(or.getX(), !or.isXNegated());
                }
            } else {
                semantics.refine(condition, outcome, this);
            }
        }

        @Override
        public boolean narrow(ValueNode node, V value) {
            if (infeasible) {
                return false;
            }
            ValueNode current = node;
            while (true) {
                V before = valueOf(current);
                V after = lattice.meet(before, value);
                if (lattice.isBottom(after)) {
                    infeasible = true;
                    return false;
                }
                if (!lattice.leq(before, after)) {
                    if (narrowed == null) {
                        narrowed = EconomicMap.create(Equivalence.IDENTITY, state.narrowed);
                    }
                    narrowed.put(current, after);
                    cache.clear();
                }
                /* A Pi or proxy has the same value as its original, so the original is narrowed too. */
                if (current instanceof ValueProxy proxy) {
                    current = proxy.getOriginalNode();
                } else {
                    return true;
                }
            }
        }

        private static TriState negate(TriState value, boolean negate) {
            if (!negate || value.isUnknown()) {
                return value;
            }
            return TriState.get(!value.toBoolean());
        }
    }
}
