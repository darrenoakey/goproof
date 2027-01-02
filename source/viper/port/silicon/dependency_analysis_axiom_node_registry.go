// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/AxiomNodeRegistry.scala

package silicon

import (
	"sync"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// AxiomNodes is the final class
//
//	AxiomNodes(nodes: Vector[AxiomAssumptionNode], idsByMergeInfo: Map[DependencyAnalysisMergeInfo, Set[Int]], removableInternalIds: Set[Int])
//
// An immutable view of the axiom nodes that exist at some point of a verification run.
//
// Axiom nodes are not part of the graphs of the members, which refer to them by id only, and are added once when these
// graphs are joined. Finalizing the graph of a member still has to treat them like its own nodes, for which it uses
// the lookups provided here.
type AxiomNodes struct {
	nodes                []*AxiomAssumptionNode
	idsByMergeInfo       rt.Map[silver.DependencyAnalysisMergeInfo, rt.Set[int]]
	removableInternalIds rt.Set[int]
}

func newAxiomNodes(nodes []*AxiomAssumptionNode, idsByMergeInfo rt.Map[silver.DependencyAnalysisMergeInfo, rt.Set[int]],
	removableInternalIds rt.Set[int]) *AxiomNodes {
	return &AxiomNodes{nodes: nodes, idsByMergeInfo: idsByMergeInfo, removableInternalIds: removableInternalIds}
}

// NewAxiomNodes is the constructor of AxiomNodes.
func NewAxiomNodes(nodes []*AxiomAssumptionNode, idsByMergeInfo rt.Map[silver.DependencyAnalysisMergeInfo, rt.Set[int]],
	removableInternalIds rt.Set[int]) *AxiomNodes {
	return newAxiomNodes(nodes, idsByMergeInfo, removableInternalIds)
}

// Nodes is the param val `nodes`.
func (x *AxiomNodes) Nodes() []*AxiomAssumptionNode { return x.nodes }

// IdsWithMergeInfo is `def idsWithMergeInfo(mergeInfo: DependencyAnalysisMergeInfo): Set[Int] = idsByMergeInfo.getOrElse(mergeInfo, Set.empty)`.
func (x *AxiomNodes) IdsWithMergeInfo(mergeInfo silver.DependencyAnalysisMergeInfo) rt.Set[int] {
	return x.idsByMergeInfo.GetOrElse(mergeInfo, func() rt.Set[int] { return rt.EmptySet[int]() })
}

// IsRemovableInternalNode is `def isRemovableInternalNode(id: Int): Boolean = removableInternalIds.contains(id)`.
func (x *AxiomNodes) IsRemovableInternalNode(id int) bool { return x.removableInternalIds.Contains(id) }

// Added is `private[dependencyAnalysis] def added(node: AxiomAssumptionNode): AxiomNodes`.
func (x *AxiomNodes) Added(node *AxiomAssumptionNode) *AxiomNodes {
	newIdsByMergeInfo := x.idsByMergeInfo
	if node.MergeInfo().IsMerge() {
		newIdsByMergeInfo = x.idsByMergeInfo.Updated(node.MergeInfo(),
			x.IdsWithMergeInfo(node.MergeInfo()).Plus(node.Id()))
	}
	newRemovableInternalIds := x.removableInternalIds
	if DependencyGraphHelper.IsRemovableInternalNode(node) {
		newRemovableInternalIds = x.removableInternalIds.Plus(node.Id())
	}
	return newAxiomNodes(rt.Append(x.nodes, node), newIdsByMergeInfo, newRemovableInternalIds)
}

// AxiomNodesObjT holds the members of the Scala companion object AxiomNodes.
type AxiomNodesObjT struct{ _ byte }

// AxiomNodesObj is the singleton of the object AxiomNodes.
var AxiomNodesObj = &AxiomNodesObjT{}

// Empty is `val empty: AxiomNodes = new AxiomNodes(Vector.empty, Map.empty, Set.empty)`.
func (*AxiomNodesObjT) Empty() *AxiomNodes {
	return newAxiomNodes(nil, rt.EmptyMap[silver.DependencyAnalysisMergeInfo, rt.Set[int]](), rt.EmptySet[int]())
}

// AxiomNodeRegistry creates and stores the axiom nodes of all provers of a verification run.
// Axioms are emitted while verifiers read the current nodes, hence the registry can be used concurrently.
//
// The Scala class `AxiomNodeRegistry(options: DependencyAnalysisOptions)`.
type AxiomNodeRegistry struct {
	options *DependencyAnalysisOptions

	// mu guards current, the Scala `@volatile private var _current` updated in a `synchronized` block.
	mu      sync.Mutex
	current *AxiomNodes
}

// NewAxiomNodeRegistry is the constructor of AxiomNodeRegistry.
func NewAxiomNodeRegistry(options *DependencyAnalysisOptions) *AxiomNodeRegistry {
	x := &AxiomNodeRegistry{options: options}
	x.current = AxiomNodesObj.Empty()
	return x
}

// Current is `def current: AxiomNodes = _current`.
func (x *AxiomNodeRegistry) Current() *AxiomNodes {
	x.mu.Lock()
	defer x.mu.Unlock()
	return x.current
}

// AddAxiom is `def addAxiom(assumption: Term, axiomInfo: DependencyAnalysisAxiomInfo, description: Option[String] = None): Int`.
// Scala default arguments are passed explicitly by callers.
// @return the id of the newly created node
func (x *AxiomNodeRegistry) AddAxiom(assumption Term, axiomInfo *DependencyAnalysisAxiomInfo, description rt.Option[string]) int {
	analysisInfos := DependencyAnalyzerObj.CheckedInfos(axiomInfo.AnalysisInfos(), axiomInfo.MemberStr(), x.options)
	node := DependencyNodeFactory.CreateAxiomAssumptionNode(assumption, description,
		NodeMetadataObj.ForAssumption(analysisInfos, axiomInfo.MemberStr()))
	x.mu.Lock()
	x.current = x.current.Added(node)
	x.mu.Unlock()
	return node.Id()
}
