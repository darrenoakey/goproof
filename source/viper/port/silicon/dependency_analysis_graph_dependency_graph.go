// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/graph/DependencyGraph.scala

package silicon

import (
	"fmt"
	"os"
	"strconv"
	"strings"
	"sync/atomic"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyGraphHelperT holds the members of the Scala object DependencyGraphHelper.
type DependencyGraphHelperT struct {
	// idCounter is the Scala `private val idCounter: AtomicInteger = new AtomicInteger(0)`.
	idCounter atomic.Int64
}

// DependencyGraphHelper is the singleton value of the object DependencyGraphHelper.
var DependencyGraphHelper = &DependencyGraphHelperT{}

// NextId is `def nextId(): Int`. Helper function used to ensure uniqueness of all dependency node ids.
func (h *DependencyGraphHelperT) NextId() int {
	return int(h.idCounter.Add(1) - 1) // getAndIncrement
}

// IsRemovableInternalNode is `def isRemovableInternalNode(node: DependencyAnalysisNode): Boolean`.
// Whether the node is removed from the final graph of a member, unless debugging is enabled.
func (h *DependencyGraphHelperT) IsRemovableInternalNode(node DependencyAnalysisNode) bool {
	switch node.(type) {
	case *InfeasibilityNode:
		return false // infeasibility nodes are required for some of the graph queries
	default:
		_, isInternal := node.OriginType().(silver.InternalType)
		return isInternal &&
			len(node.JoinInfos()) == 0 // join nodes must not be removed because we need them for joining the graphs later on
	}
}

// DependencyGraphState is the sealed trait `DependencyGraphState`.
type DependencyGraphState interface {
	Is_DependencyGraphState()
}

// Init is the class `Init extends DependencyGraphState`.
type Init struct{ _ byte }

// NewInit is the constructor of Init.
func NewInit() *Init { return &Init{} }

func (*Init) Is_DependencyGraphState() {}

// IntraProcedural is the class `IntraProcedural extends DependencyGraphState`.
type IntraProcedural struct{ _ byte }

// NewIntraProcedural is the constructor of IntraProcedural.
func NewIntraProcedural() *IntraProcedural { return &IntraProcedural{} }

func (*IntraProcedural) Is_DependencyGraphState() {}

// Final is the class `Final extends DependencyGraphState`.
type Final struct{ _ byte }

// NewFinal is the constructor of Final.
func NewFinal() *Final { return &Final{} }

func (*Final) Is_DependencyGraphState() {}

// ReadOnlyDependencyGraph is the trait `ReadOnlyDependencyGraph[T <: DependencyGraphState]`.
type ReadOnlyDependencyGraph[T DependencyGraphState] interface {
	Is_ReadOnlyDependencyGraph()

	GetNodes() rt.Set[DependencyAnalysisNode]
	GetAssumptionNodes() rt.Set[GeneralAssumptionNode]
	GetAssertionNodes() rt.Set[GeneralAssertionNode]

	GetNodeById(id int) rt.Option[DependencyAnalysisNode]
	GetNodesByIds(targets rt.Set[int]) rt.Set[DependencyAnalysisNode]

	// GetIntraMethodEdges returns a map from node to the set of direct dependencies in the intraprocedural graph.
	GetIntraMethodEdges() rt.Map[int, rt.Set[int]]

	// GetEdgesConnectingMethodsDownwards returns all interprocedural downward edges in the graph as a map from node to all its direct downward dependencies.
	// A downward edge connects a node representing the proof of a property to a node representing the assumption of
	// said property in another verification component.
	// For example, a downward edge may connect a postcondition with a corresponding method call.
	GetEdgesConnectingMethodsDownwards() rt.Map[int, rt.Set[int]]

	// GetEdgesConnectingMethodsUpwards returns all interprocedural upwards edges in the graph as a map from node to all its direct upwards dependencies.
	// An upwards edge connects a node justifying an assumption (by proving it) to a node representing the specification
	// element depending on it in another verification component.
	// For example, an upwards edge may connect a method call with a corresponding precondition.
	GetEdgesConnectingMethodsUpwards() rt.Map[int, rt.Set[int]] // e.g. edges connecting PREconditions with method/function calls

	// GetAllEdges returns a map from node to the set of direct dependencies, where all types of edges are included.
	GetAllEdges() rt.Map[int, rt.Set[int]]

	// GetAllEdges2 is `getAllEdges(includeUpwardEdges: Boolean, includeDownwardEdges: Boolean)`.
	// includeUpwardEdges: if set to true, interprocedural upward edges are included in the result
	// includeDownwardEdges: if set to true, interprocedural downward edges are included in the result
	// returns a map from node to the set of direct dependencies
	GetAllEdges2(includeUpwardEdges bool, includeDownwardEdges bool) rt.Map[int, rt.Set[int]]

	// ComputeDependencies
	// nodesToAnalyze the set of dependency nodes for which all dependencies should be computed
	// includeInfeasibilityNodes if set to true, dependencies found via infeasibility nodes are included in the result
	// includeUpwardEdges if set to true, interprocedural upward edges are taken into account
	// includeDownwardEdges if set to true, interprocedural downward edges are taken into account
	// returns the set of dependencies of the provided sources
	ComputeDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
		includeDownwardEdges bool) rt.Set[DependencyAnalysisNode]

	// ComputeDependents
	// nodesToAnalyze the set of dependency nodes for which all dependents should be computed
	// includeInfeasibilityNodes if set to true, dependents found via infeasibility nodes are included in the result
	// includeUpwardEdges if set to true, interprocedural upward edges are taken into account
	// includeDownwardEdges if set to true, interprocedural downward edges are taken into account
	// returns the set of dependents of the provided sources
	ComputeDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
		includeDownwardEdges bool) rt.Set[DependencyAnalysisNode]

	// ComputeDirectDependencies
	// nodesToAnalyze the set of dependency nodes for which the direct dependencies should be computed
	// includeInfeasibilityNodes if set to true, dependencies found via infeasibility nodes are included in the result
	// includeUpwardEdges if set to true, interprocedural upward edges are taken into account
	// includeDownwardEdges if set to true, interprocedural downward edges are taken into account
	// returns the set of direct dependencies of the provided sources
	ComputeDirectDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
		includeDownwardEdges bool) rt.Set[DependencyAnalysisNode]

	// ComputeDirectDependents
	// nodesToAnalyze the set of dependency nodes for which the direct dependents should be computed
	// includeInfeasibilityNodes if set to true, dependents found via infeasibility nodes are included in the result
	// includeUpwardEdges if set to true, interprocedural upward edges are taken into account
	// includeDownwardEdges if set to true, interprocedural downward edges are taken into account
	// returns the set of direct dependents of the provided targets
	ComputeDirectDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
		includeDownwardEdges bool) rt.Set[DependencyAnalysisNode]

	// ExportGraph exports the graph to the folder 'dirName'.
	ExportGraph(dirName string)
}

// DependencyGraph is the class `DependencyGraph[T <: DependencyGraphState] extends ReadOnlyDependencyGraph[T]`.
type DependencyGraph[T DependencyGraphState] struct {
	intraMethodEdges                *rt.MutMap[int, rt.Set[int]]
	edgesConnectingMethodsDownwards *rt.MutMap[int, rt.Set[int]] // e.g. edges connecting POSTcondition with method/function calls
	edgesConnectingMethodsUpwards   *rt.MutMap[int, rt.Set[int]] // e.g. edges connecting PREconditions with method/function calls
	allEdges                        *rt.MutMap[int, rt.Set[int]] // should contain exactly all edges from intraMethodEdges, edgesConnectingMethodsDownwards, edgesConnectingMethodsUpwards
	// TODO ake: collect vacuous proof information
	// private val vacuousProofs: mutable.Set[Int] = mutable.Set()

	assumptionNodes *rt.MutMap[int, GeneralAssumptionNode]
	assertionNodes  *rt.MutMap[int, GeneralAssertionNode]
}

// NewDependencyGraph is the constructor of DependencyGraph.
func NewDependencyGraph[T DependencyGraphState]() *DependencyGraph[T] {
	return &DependencyGraph[T]{
		intraMethodEdges:                rt.NewMutMap[int, rt.Set[int]](),
		edgesConnectingMethodsDownwards: rt.NewMutMap[int, rt.Set[int]](),
		edgesConnectingMethodsUpwards:   rt.NewMutMap[int, rt.Set[int]](),
		allEdges:                        rt.NewMutMap[int, rt.Set[int]](),
		assumptionNodes:                 rt.NewMutMap[int, GeneralAssumptionNode](),
		assertionNodes:                  rt.NewMutMap[int, GeneralAssertionNode](),
	}
}

func (g *DependencyGraph[T]) Is_ReadOnlyDependencyGraph() {}

// GetNodes is `def getNodes: Set[DependencyAnalysisNode] = getAssumptionNodes ++ getAssertionNodes`.
func (g *DependencyGraph[T]) GetNodes() rt.Set[DependencyAnalysisNode] {
	return rt.UpSet[DependencyAnalysisNode](g.GetAssumptionNodes()).Union(rt.UpSet[DependencyAnalysisNode](g.GetAssertionNodes()))
}

// GetAssumptionNodes is `def getAssumptionNodes: Set[GeneralAssumptionNode] = assumptionNodes.values.toSet`.
func (g *DependencyGraph[T]) GetAssumptionNodes() rt.Set[GeneralAssumptionNode] {
	return rt.SetOf(g.assumptionNodes.Values()...)
}

// GetAssertionNodes is `def getAssertionNodes: Set[GeneralAssertionNode] = assertionNodes.values.toSet`.
func (g *DependencyGraph[T]) GetAssertionNodes() rt.Set[GeneralAssertionNode] {
	return rt.SetOf(g.assertionNodes.Values()...)
}

// GetIntraMethodEdges is `def getIntraMethodEdges: Map[Int, Set[Int]] = intraMethodEdges.toMap`.
func (g *DependencyGraph[T]) GetIntraMethodEdges() rt.Map[int, rt.Set[int]] {
	return g.intraMethodEdges.ToMap()
}

// GetEdgesConnectingMethodsDownwards is `def getEdgesConnectingMethodsDownwards: Map[Int, Set[Int]] = edgesConnectingMethodsDownwards.toMap`.
func (g *DependencyGraph[T]) GetEdgesConnectingMethodsDownwards() rt.Map[int, rt.Set[int]] {
	return g.edgesConnectingMethodsDownwards.ToMap()
}

// GetEdgesConnectingMethodsUpwards is `def getEdgesConnectingMethodsUpwards: Map[Int, Set[Int]] = edgesConnectingMethodsUpwards.toMap`.
func (g *DependencyGraph[T]) GetEdgesConnectingMethodsUpwards() rt.Map[int, rt.Set[int]] {
	return g.edgesConnectingMethodsUpwards.ToMap()
}

// GetNodeById is `def getNodeById(id: Int): Option[DependencyAnalysisNode] = assumptionNodes.get(id).orElse(assertionNodes.get(id))`.
func (g *DependencyGraph[T]) GetNodeById(id int) rt.Option[DependencyAnalysisNode] {
	if n, ok := g.assumptionNodes.Lookup(id); ok {
		return rt.Some[DependencyAnalysisNode](n)
	}
	if n, ok := g.assertionNodes.Lookup(id); ok {
		return rt.Some[DependencyAnalysisNode](n)
	}
	return rt.None[DependencyAnalysisNode]()
}

// GetNodesByIds is `def getNodesByIds(targets: Set[Int]): Set[DependencyAnalysisNode] = targets flatMap getNodeById`.
func (g *DependencyGraph[T]) GetNodesByIds(targets rt.Set[int]) rt.Set[DependencyAnalysisNode] {
	var out []DependencyAnalysisNode
	for _, id := range targets.ToSeq() {
		if n := g.GetNodeById(id); n.IsDefined() {
			out = append(out, n.Get())
		}
	}
	return rt.SetOf(out...)
}

// GetAllEdges is `def getAllEdges: Map[Int, Set[Int]] = allEdges.toMap`.
func (g *DependencyGraph[T]) GetAllEdges() rt.Map[int, rt.Set[int]] {
	return g.allEdges.ToMap()
}

// GetAllEdges2 is `def getAllEdges(includeUpwardEdges: Boolean, includeDownwardEdges: Boolean): Map[Int, Set[Int]] = selectEdges(includeUpwardEdges, includeDownwardEdges).toMap`.
func (g *DependencyGraph[T]) GetAllEdges2(includeUpwardEdges bool, includeDownwardEdges bool) rt.Map[int, rt.Set[int]] {
	return g.selectEdges(includeUpwardEdges, includeDownwardEdges)
}

// selectEdges returns the selected edges as a map from node to its direct dependencies.
// The Scala result may be the graph's internal map rather than a copy; the Go result is always an immutable snapshot.
func (g *DependencyGraph[T]) selectEdges(includeUpwardEdges bool, includeDownwardEdges bool) rt.Map[int, rt.Set[int]] {
	if includeDownwardEdges && includeUpwardEdges {
		return g.allEdges.ToMap()
	} else if !includeDownwardEdges && !includeUpwardEdges {
		return g.intraMethodEdges.ToMap()
	} else {
		interproceduralEdges := g.edgesConnectingMethodsUpwards
		if includeDownwardEdges {
			interproceduralEdges = g.edgesConnectingMethodsDownwards
		}
		merged := g.intraMethodEdges.Clone()
		for _, e := range interproceduralEdges.Entries() {
			merged.Put(e.F1, dependencyGraphEdgesOf(merged.ToMap(), e.F1).Union(e.F2))
		}
		return merged.ToMap()
	}
}

// reverseEdges is `private def reverseEdges(edges: collection.Map[Int, Set[Int]]): collection.Map[Int, Set[Int]]`.
func (g *DependencyGraph[T]) reverseEdges(edges rt.Map[int, rt.Set[int]]) rt.Map[int, rt.Set[int]] {
	reversed := rt.NewMutMap[int, rt.Set[int]]()
	for _, e := range edges.Entries() {
		for _, source := range e.F2.ToSeq() {
			reversed.Put(source, reversed.GetOrElse(source, func() rt.Set[int] { return rt.EmptySet[int]() }).Plus(e.F1))
		}
	}
	return reversed.ToMap()
}

// infeasibilityNodeIdsToSkip is `private def infeasibilityNodeIdsToSkip(includeInfeasibilityNodes: Boolean): Set[Int]`.
func (g *DependencyGraph[T]) infeasibilityNodeIdsToSkip(includeInfeasibilityNodes bool) rt.Set[int] {
	if includeInfeasibilityNodes {
		return rt.EmptySet[int]()
	}
	var ids []int
	for _, node := range g.assumptionNodes.Values() {
		if inf, ok := node.(*InfeasibilityNode); ok {
			ids = append(ids, inf.Id())
		}
	}
	return rt.SetOf(ids...)
}

// computeReachableIds returns startIds and all nodes reachable from them via the given edges without entering a node in skippedIds.
func (g *DependencyGraph[T]) computeReachableIds(startIds rt.Set[int], edges rt.Map[int, rt.Set[int]], skippedIds rt.Set[int]) rt.Set[int] {
	visited := rt.NewMutSet[int](startIds.ToSeq()...)
	queue := rt.NewBuffer[int](startIds.ToSeq()...)
	for queue.NonEmpty() {
		dependencyGraphEdgesOf(edges, queue.Dequeue()).Foreach(func(next int) {
			if !skippedIds.Contains(next) && visited.Add(next) {
				queue.Append(next)
			}
		})
	}
	return visited.ToSet()
}

// TODO ake: collect vacuous proof information
// def getVacuousProofs: Set[Int] = vacuousProofs.toSet

// AddAssumptionNode is `def addAssumptionNode(node: GeneralAssumptionNode): Unit`.
func (g *DependencyGraph[T]) AddAssumptionNode(node GeneralAssumptionNode) {
	g.assumptionNodes.Put(node.Id(), node)
}

// AddAssumptionNodes is `def addAssumptionNodes(newNodes: Iterable[GeneralAssumptionNode]): Unit`.
func (g *DependencyGraph[T]) AddAssumptionNodes(newNodes []GeneralAssumptionNode) {
	for _, n := range newNodes {
		g.AddAssumptionNode(n)
	}
}

// AddNode is `def addNode(node: DependencyAnalysisNode): Unit`.
func (g *DependencyGraph[T]) AddNode(node DependencyAnalysisNode) {
	switch n := node.(type) {
	case GeneralAssertionNode:
		g.AddAssertionNode(n)
	case GeneralAssumptionNode:
		g.AddAssumptionNode(n)
	default:
		panic(rt.NewMatchError(node))
	}
}

// AddAssertionNode is `def addAssertionNode(node: GeneralAssertionNode): Unit`.
func (g *DependencyGraph[T]) AddAssertionNode(node GeneralAssertionNode) {
	g.assertionNodes.Put(node.Id(), node)
}

// AddAssertionNodes is `def addAssertionNodes(newNodes: Iterable[GeneralAssertionNode]): Unit`.
func (g *DependencyGraph[T]) AddAssertionNodes(newNodes []GeneralAssertionNode) {
	for _, n := range newNodes {
		g.AddAssertionNode(n)
	}
}

// AddEdges is `def addEdges(source: Int, targets: Set[Int]): Unit = addEdges(Set(source), targets)`.
func (g *DependencyGraph[T]) AddEdges(source int, targets rt.Set[int]) {
	g.AddEdges3(rt.SetOf(source), targets)
}

// AddEdges2 is `def addEdges(sources: Set[Int], target: Int): Unit`.
func (g *DependencyGraph[T]) AddEdges2(sources rt.Set[int], target int) {
	dependencyGraphAddSources(g.allEdges, sources, target)
	dependencyGraphAddSources(g.intraMethodEdges, sources, target)
}

// addToAllEdges is `private def addToAllEdges(sources: Set[Int], target: Int): Unit`.
func (g *DependencyGraph[T]) addToAllEdges(sources rt.Set[int], target int) {
	dependencyGraphAddSources(g.allEdges, sources, target)
}

// AddEdges3 is `def addEdges(sources: Set[Int], targets: Set[Int]): Unit = targets foreach (addEdges(sources, _))`.
func (g *DependencyGraph[T]) AddEdges3(sources rt.Set[int], targets rt.Set[int]) {
	for _, t := range targets.ToSeq() {
		g.AddEdges2(sources, t)
	}
}

// AddEdgesConnectingMethodsDownwards is `def addEdgesConnectingMethodsDownwards(sources: Set[Int], target: Int): Unit`.
func (g *DependencyGraph[T]) AddEdgesConnectingMethodsDownwards(sources rt.Set[int], target int) {
	g.addToAllEdges(sources, target)
	dependencyGraphAddSources(g.edgesConnectingMethodsDownwards, sources, target)
}

// AddEdgesConnectingMethodsDownwards2 is `def addEdgesConnectingMethodsDownwards(sources: Set[Int], targets: Set[Int]): Unit`.
func (g *DependencyGraph[T]) AddEdgesConnectingMethodsDownwards2(sources rt.Set[int], targets rt.Set[int]) {
	for _, t := range targets.ToSeq() {
		g.AddEdgesConnectingMethodsDownwards(sources, t)
	}
}

// AddEdgesConnectingMethodsDownwards3 is `def addEdgesConnectingMethodsDownwards(source: Int, targets: Set[Int]): Unit = addEdgesConnectingMethodsDownwards(Set(source), targets)`.
func (g *DependencyGraph[T]) AddEdgesConnectingMethodsDownwards3(source int, targets rt.Set[int]) {
	g.AddEdgesConnectingMethodsDownwards2(rt.SetOf(source), targets)
}

// AddEdgesConnectingMethodsUpwards is `def addEdgesConnectingMethodsUpwards(sources: Set[Int], target: Int): Unit`.
func (g *DependencyGraph[T]) AddEdgesConnectingMethodsUpwards(sources rt.Set[int], target int) {
	g.addToAllEdges(sources, target)
	dependencyGraphAddSources(g.edgesConnectingMethodsUpwards, sources, target)
}

// AddEdgesConnectingMethodsUpwards2 is `def addEdgesConnectingMethodsUpwards(sources: Set[Int], targets: Set[Int]): Unit`.
func (g *DependencyGraph[T]) AddEdgesConnectingMethodsUpwards2(sources rt.Set[int], targets rt.Set[int]) {
	for _, t := range targets.ToSeq() {
		g.AddEdgesConnectingMethodsUpwards(sources, t)
	}
}

// AddEdgesConnectingMethodsUpwards3 is `def addEdgesConnectingMethodsUpwards(source: Int, targets: Set[Int]): Unit = addEdgesConnectingMethodsUpwards(Set(source), targets)`.
func (g *DependencyGraph[T]) AddEdgesConnectingMethodsUpwards3(source int, targets rt.Set[int]) {
	g.AddEdgesConnectingMethodsUpwards2(rt.SetOf(source), targets)
}

// TODO ake: collect vacuous proof information
// def addVacuousProof(assertionId: Int): Unit = {
//   vacuousProofs.add(assertionId)
// }

// ComputeDependencies is `def computeDependencies(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean, includeUpwardEdges: Boolean, includeDownwardEdges: Boolean): Set[DependencyAnalysisNode]`.
func (g *DependencyGraph[T]) ComputeDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
	includeDownwardEdges bool) rt.Set[DependencyAnalysisNode] {
	edges := g.selectEdges(includeUpwardEdges, includeDownwardEdges)
	return g.GetNodesByIds(g.computeReachableIds(dependencyGraphNodeIds(nodesToAnalyze), edges, g.infeasibilityNodeIdsToSkip(includeInfeasibilityNodes)))
}

// ComputeDirectDependencies is `def computeDirectDependencies(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean, includeUpwardEdges: Boolean, includeDownwardEdges: Boolean): Set[DependencyAnalysisNode]`.
func (g *DependencyGraph[T]) ComputeDirectDependencies(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
	includeDownwardEdges bool) rt.Set[DependencyAnalysisNode] {
	infeasibilityNodeIds := g.infeasibilityNodeIdsToSkip(includeInfeasibilityNodes)
	edges := g.selectEdges(includeUpwardEdges, includeDownwardEdges)
	targetsBySourceInfo := rt.GroupBy(nodesToAnalyze.ToSeq(), func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})
	var candidates []DependencyAnalysisNode
	for _, n := range rt.Concat(rt.Up[DependencyAnalysisNode](g.assumptionNodes.Values()), rt.Up[DependencyAnalysisNode](g.assertionNodes.Values())) {
		if targetsBySourceInfo.Contains(n.SourceInfo()) {
			candidates = append(candidates, n)
		}
	}
	nodeIdsBySourceInfo := rt.GroupBy(candidates, func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	}).MapValues(dependencyGraphIdsOf)
	var depIds []int
	for _, e := range targetsBySourceInfo.Entries() {
		sourceInfo, nodes := e.F1, e.F2
		sourceInfoNodeIds := rt.SetOf(nodeIdsBySourceInfo.GetOrElse(sourceInfo, func() []int { return nil })...)
		depIds = append(depIds, g.getDirectDependenciesInternal(rt.SetOf(dependencyGraphIdsOf(nodes)...).ToSeq(), sourceInfo, sourceInfoNodeIds, infeasibilityNodeIds, edges).ToSeq()...)
	}
	var out []DependencyAnalysisNode
	for _, id := range depIds {
		if n := g.GetNodeById(id); n.IsDefined() {
			out = append(out, n.Get())
		}
	}
	return rt.SetOf(out...)
}

// getDirectDependenciesInternal is `private def getDirectDependenciesInternal(initQueue: List[Int], targetSourceInfo: DependencyAnalysisSourceInfo, sourceInfoNodeIds: Set[Int], infeasibilityNodeIds: Set[Int], edges: collection.Map[Int, Set[Int]]): Set[Int]`.
func (g *DependencyGraph[T]) getDirectDependenciesInternal(initQueue []int, targetSourceInfo silver.DependencyAnalysisSourceInfo, sourceInfoNodeIds rt.Set[int],
	infeasibilityNodeIds rt.Set[int], edges rt.Map[int, rt.Set[int]]) rt.Set[int] {
	rt.Assert(rt.SetOf(initQueue...).SubsetOf(sourceInfoNodeIds), func() string {
		return fmt.Sprintf("Target ids do not all belong to sourceInfo %s", targetSourceInfo.String())
	})
	visited := rt.NewMutSet[int]()
	result := rt.NewMutSet[int]()
	queued := rt.NewMutSet[int](initQueue...)
	queue := rt.NewBuffer[int](initQueue...)
	for queue.NonEmpty() {
		newVisits := dependencyGraphEdgesOf(edges, queue.Dequeue()).Diff(infeasibilityNodeIds).Diff(visited.ToSet())
		newQueues := newVisits.Intersect(sourceInfoNodeIds)
		visited.AddAll(newVisits.ToSeq())
		result.AddAll(newVisits.Diff(newQueues).ToSeq())
		newQueues.Foreach(func(id int) {
			if queued.Add(id) {
				queue.Append(id)
			}
		})
	}
	return result.ToSet()
}

// ComputeDependents is `def computeDependents(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean, includeUpwardEdges: Boolean, includeDownwardEdges: Boolean): Set[DependencyAnalysisNode]`.
func (g *DependencyGraph[T]) ComputeDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
	includeDownwardEdges bool) rt.Set[DependencyAnalysisNode] {
	dependents := g.reverseEdges(g.selectEdges(includeUpwardEdges, includeDownwardEdges))
	return g.GetNodesByIds(g.computeReachableIds(dependencyGraphNodeIds(nodesToAnalyze), dependents, g.infeasibilityNodeIdsToSkip(includeInfeasibilityNodes)))
}

// ComputeDirectDependents is `def computeDirectDependents(nodesToAnalyze: Set[DependencyAnalysisNode], includeInfeasibilityNodes: Boolean, includeUpwardEdges: Boolean, includeDownwardEdges: Boolean): Set[DependencyAnalysisNode]`.
func (g *DependencyGraph[T]) ComputeDirectDependents(nodesToAnalyze rt.Set[DependencyAnalysisNode], includeInfeasibilityNodes bool, includeUpwardEdges bool,
	includeDownwardEdges bool) rt.Set[DependencyAnalysisNode] {
	infeasibilityNodeIds := g.infeasibilityNodeIdsToSkip(includeInfeasibilityNodes)
	visited := rt.NewMutSet[int]()
	result := rt.NewMutSet[int]()
	queue := dependencyGraphNodeIds(nodesToAnalyze)
	sourceSourceInfos := rt.SetOf(rt.Map1(nodesToAnalyze.ToSeq(), func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})...)
	dependents := g.reverseEdges(g.selectEdges(includeUpwardEdges, includeDownwardEdges))
	for queue.NonEmpty() {
		visited.AddAll(queue.ToSeq())
		var next []int
		for _, id := range queue.ToSeq() {
			next = append(next, dependencyGraphEdgesOf(dependents, id).ToSeq()...)
		}
		newVisits := rt.SetOf(next...).Diff(infeasibilityNodeIds).Diff(visited.ToSet())
		newQueues := dependencyGraphNodeIds(g.GetNodesByIds(newVisits).Filter(func(n DependencyAnalysisNode) bool {
			return sourceSourceInfos.Contains(n.SourceInfo())
		}))
		result.AddAll(newVisits.Diff(newQueues).ToSeq())
		queue = newQueues.Diff(visited.ToSet())
	}
	var out []DependencyAnalysisNode
	for _, id := range result.ToSeq() {
		if n := g.GetNodeById(id); n.IsDefined() {
			out = append(out, n.Get())
		}
	}
	return rt.SetOf(out...)
}

// removeAllEdgesForNodes removes the provided nodes from all edge maps while preserving the transitive closure of the remaining nodes:
// an edge to a removed node is replaced by edges to all remaining nodes reachable via removed nodes only.
func (g *DependencyGraph[T]) removeAllEdgesForNodes(nodeIds rt.Set[int]) {
	removeEdgesFromMap := func(edges *rt.MutMap[int, rt.Set[int]]) {
		edgesOfRemovedNodes := edges.ToMap().Filter(func(k int, _ rt.Set[int]) bool {
			return nodeIds.Contains(k)
		})
		remainingSuccessors := rt.NewMutMap[int, rt.Set[int]]()

		computeRemainingSuccessors := func(removedId int) rt.Set[int] {
			if known, ok := remainingSuccessors.Lookup(removedId); ok {
				return known
			}
			result := rt.NewMutSet[int]()
			visited := rt.NewMutSet[int](removedId)
			workList := rt.NewBuffer[int](removedId)
			for workList.NonEmpty() {
				dependencyGraphEdgesOf(edgesOfRemovedNodes, workList.Pop()).Foreach(func(successor int) {
					if !nodeIds.Contains(successor) {
						result.Add(successor)
					} else if known, ok := remainingSuccessors.Lookup(successor); ok {
						result.AddAll(known.ToSeq())
					} else if visited.Add(successor) {
						workList.Push(successor)
					}
				})
			}
			computed := result.ToSet()
			remainingSuccessors.Put(removedId, computed)
			return computed
		}

		nodeIds.Foreach(func(id int) {
			edges.Remove(id)
		})
		for _, k := range edges.Keys() {
			successors := edges.Apply(k)
			removed := successors.Filter(nodeIds.Contains)
			remaining := successors.Filter(func(s int) bool { return !nodeIds.Contains(s) })
			if removed.IsEmpty() {
				edges.Put(k, successors)
			} else {
				flat := rt.EmptySet[int]()
				for _, r := range removed.ToSeq() {
					flat = flat.Union(computeRemainingSuccessors(r))
				}
				edges.Put(k, remaining.Union(flat))
			}
		}
	}

	removeEdgesFromMap(g.intraMethodEdges)
	removeEdgesFromMap(g.edgesConnectingMethodsDownwards)
	removeEdgesFromMap(g.edgesConnectingMethodsUpwards)
	removeEdgesFromMap(g.allEdges)
}

// RemoveLabelNodes is `def removeLabelNodes(): Unit`.
// Removes all label nodes while perceiving the transitive closure by adding edges between the predecessors and successors.
func (g *DependencyGraph[T]) RemoveLabelNodes() {
	var ids []int
	for _, node := range g.assumptionNodes.Values() {
		if n, ok := node.(*LabelNode); ok {
			ids = append(ids, n.Id())
		}
	}
	idsToRemove := rt.SetOf(ids...)
	g.removeAllEdgesForNodes(idsToRemove)
	g.removeNodes(idsToRemove)
}

// RemoveInternalNodes is `def removeInternalNodes(isExternalInternalNode: Int => Boolean = _ => false): Unit`.
// Removes internal nodes while perceiving the transitive closure by adding edges between the predecessors and successors.
// Scala default arguments are passed explicitly by callers (the default is `func(int) bool { return false }`).
//
// isExternalInternalNode identifies internal nodes that edges refer to, but that are not part of this graph.
func (g *DependencyGraph[T]) RemoveInternalNodes(isExternalInternalNode func(int) bool) {
	var externalIds []int
	for _, k := range g.allEdges.Keys() {
		if isExternalInternalNode(k) {
			externalIds = append(externalIds, k)
		}
		for _, s := range g.allEdges.Apply(k).ToSeq() {
			if isExternalInternalNode(s) {
				externalIds = append(externalIds, s)
			}
		}
	}
	externalIdsToRemove := rt.SetOf(externalIds...)
	var internalIds []int
	for _, n := range g.GetNodes().ToSeq() {
		if DependencyGraphHelper.IsRemovableInternalNode(n) {
			internalIds = append(internalIds, n.Id())
		}
	}
	idsToRemove := rt.SetOf(internalIds...).Union(externalIdsToRemove)
	g.removeAllEdgesForNodes(idsToRemove)
	g.removeNodes(idsToRemove)
}

// removeNodes is `private def removeNodes(nodeIds: Iterable[Int])`.
func (g *DependencyGraph[T]) removeNodes(nodeIds rt.Set[int]) {
	nodeIds.Foreach(func(id int) {
		g.assumptionNodes.Remove(id)
		g.assertionNodes.Remove(id)
	})
}

// ExportGraph is `def exportGraph(dirName: String): Unit`. Exports the graph to the folder 'dirName'.
func (g *DependencyGraph[T]) ExportGraph(dirName string) {
	_ = os.MkdirAll(dirName, 0o777) // File.mkdirs() reports failure through its (ignored) result only
	g.exportNodes(dirName + "/nodes.csv")
	g.exportEdges(dirName + "/edges.csv")
}

// exportEdges is `private def exportEdges(fileName: String): Unit`.
func (g *DependencyGraph[T]) exportEdges(fileName string) {
	var builder strings.Builder
	for _, e := range g.GetIntraMethodEdges().Entries() {
		for _, s := range e.F2.ToSeq() {
			builder.WriteString(strconv.Itoa(s) + "," + strconv.Itoa(e.F1) + ",direct" + "\n")
		}
	}
	for _, e := range g.GetEdgesConnectingMethodsDownwards().Entries() {
		for _, s := range e.F2.ToSeq() {
			builder.WriteString(strconv.Itoa(s) + "," + strconv.Itoa(e.F1) + ",interprocedural downward" + "\n")
		}
	}
	for _, e := range g.GetEdgesConnectingMethodsUpwards().Entries() {
		for _, s := range e.F2.ToSeq() {
			builder.WriteString(strconv.Itoa(s) + "," + strconv.Itoa(e.F1) + ",interprocedural upward" + "\n")
		}
	}
	content := "source,target,label" + "\n" + builder.String() + "\n"
	dependencyGraphWriteFile(fileName, content)
}

// exportNodes is `private def exportNodes(fileName: String): Unit`.
func (g *DependencyGraph[T]) exportNodes(fileName string) {
	const sep = "#"
	getNodeExportString := func(node DependencyAnalysisNode) string {
		hasFailed := false
		if n, ok := node.(GeneralAssertionNode); ok {
			hasFailed = n.HasFailed()
		}
		parts := []string{
			strconv.Itoa(node.Id()), node.GetNodeType(), node.String(), node.GetNodeString(), node.SourceInfo().String(),
			node.SourceInfo().GetPositionString(), rt.Str(node.MergeInfo()), node.SourceInfo().GetDescription(), node.MemberStr(),
			strconv.FormatBool(hasFailed),
		}
		for i := range parts {
			parts[i] = strings.ReplaceAll(parts[i], "#", "@")
		}
		return strings.Join(parts, sep)
	}
	headerParts := []string{"id", "node type", "assumption type", "node info", "source info", "position", "merge info",
		"description", "member name", "failed?"}
	var builder strings.Builder
	for _, n := range g.GetNodes().ToSeq() {
		builder.WriteString(strings.ReplaceAll(getNodeExportString(n), "\n", " ") + "\n")
	}
	content := strings.Join(headerParts, sep) + "\n" + builder.String() + "\n"
	dependencyGraphWriteFile(fileName, content)
}

// dependencyGraphWriteFile is `val writer = new PrintWriter(fileName); writer.println(..); writer.close()`:
// only a failure to open the file is thrown, PrintWriter swallows later write errors.
func dependencyGraphWriteFile(fileName string, content string) {
	writer, err := os.OpenFile(fileName, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o666)
	if err != nil {
		panic(rt.NewFileNotFoundException(fileName, err))
	}
	_, _ = writer.WriteString(content)
	_ = writer.Close()
}

// dependencyGraphAddSources is the shared update of an edge map used by addEdges, addEdgesConnectingMethodsDownwards and addEdgesConnectingMethodsUpwards:
// `val oldSources = m.getOrElse(target, Set.empty); val newSources = sources.filter(_ != target); if (newSources.nonEmpty) m.update(target, oldSources ++ newSources)`.
func dependencyGraphAddSources(m *rt.MutMap[int, rt.Set[int]], sources rt.Set[int], target int) {
	oldSources := m.GetOrElse(target, func() rt.Set[int] { return rt.EmptySet[int]() })
	newSources := sources.Filter(func(s int) bool { return s != target })
	if newSources.NonEmpty() {
		m.Put(target, oldSources.Union(newSources))
	}
}

// dependencyGraphEdgesOf returns the direct dependencies of id in edges, or the empty set.
func dependencyGraphEdgesOf(edges rt.Map[int, rt.Set[int]], id int) rt.Set[int] {
	return edges.GetOrElse(id, func() rt.Set[int] { return rt.EmptySet[int]() })
}

// dependencyGraphNodeIds maps a set of nodes to the set of their ids (Scala `nodes.map(_.id)`).
func dependencyGraphNodeIds(nodes rt.Set[DependencyAnalysisNode]) rt.Set[int] {
	return rt.SetOf(dependencyGraphIdsOf(nodes.ToSeq())...)
}

// dependencyGraphIdsOf maps a slice of nodes to their ids, in order.
func dependencyGraphIdsOf(nodes []DependencyAnalysisNode) []int {
	return rt.Map1(nodes, func(n DependencyAnalysisNode) int { return n.Id() })
}
