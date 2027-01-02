// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/DependencyGraphJoiner.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyGraphJoiner is the class `DependencyGraphJoiner(name: String, memberResults: Set[IntraproceduralGraphResult],
// axiomNodes: Iterable[AxiomAssumptionNode], options: DependencyAnalysisOptions)`.
//
// * @param name Optional name for the joined graph.
// * @param memberResults The analysis results of the members to be joined.
// * @param axiomNodes The axiom nodes of all provers, which the graphs of the members refer to by id only.
type DependencyGraphJoiner struct {
	name          string
	memberResults rt.Set[*IntraproceduralGraphResult]
	axiomNodes    []*AxiomAssumptionNode
	options       *DependencyAnalysisOptions
}

// NewDependencyGraphJoiner is the constructor of DependencyGraphJoiner.
func NewDependencyGraphJoiner(name string, memberResults rt.Set[*IntraproceduralGraphResult], axiomNodes []*AxiomAssumptionNode, options *DependencyAnalysisOptions) *DependencyGraphJoiner {
	return &DependencyGraphJoiner{name: name, memberResults: memberResults, axiomNodes: axiomNodes, options: options}
}

// JoinGraphs
//
// @return Queries operating on a new dependency graph that represents all input graphs and
// all dependencies between them.
// The new graph is built by adding all existing nodes and edges of all input graphs and joining them
// via the join information stored in each node.
func (j *DependencyGraphJoiner) JoinGraphs() *FinalGraphInterpreter {
	newGraph := NewDependencyGraph[*Final]()

	var keptAxiomNodes []*AxiomAssumptionNode
	if j.options.EnableDebugging() {
		keptAxiomNodes = j.axiomNodes
	} else {
		keptAxiomNodes = rt.Filter(j.axiomNodes, func(n *AxiomAssumptionNode) bool {
			return !DependencyGraphHelper.IsRemovableInternalNode(n)
		})
	}
	axiomJoinNodes := rt.Filter(keptAxiomNodes, func(n *AxiomAssumptionNode) bool {
		return len(n.JoinInfos()) > 0
	})

	newGraph.AddAssumptionNodes(rt.Up[GeneralAssumptionNode](keptAxiomNodes))
	var memberAssumptionNodes []GeneralAssumptionNode
	var memberAssertionNodes []GeneralAssertionNode
	for _, result := range j.memberResults.ToSeq() {
		memberAssumptionNodes = append(memberAssumptionNodes, result.Graph().GetAssumptionNodes().ToSeq()...)
	}
	newGraph.AddAssumptionNodes(rt.SetOf(memberAssumptionNodes...).ToSeq())
	for _, result := range j.memberResults.ToSeq() {
		memberAssertionNodes = append(memberAssertionNodes, result.Graph().GetAssertionNodes().ToSeq()...)
	}
	newGraph.AddAssertionNodes(rt.SetOf(memberAssertionNodes...).ToSeq())
	for _, result := range j.memberResults.ToSeq() {
		for _, e := range result.Graph().GetAllEdges().Entries() {
			newGraph.AddEdges2(e.F2, e.F1)
		}
	}

	var joinSourceNodesList []DependencyAnalysisNode
	var joinSinkNodesList []DependencyAnalysisNode
	for _, result := range j.memberResults.ToSeq() {
		joinSourceNodesList = append(joinSourceNodesList, result.JoinSourceNodes().ToSeq()...)
		joinSinkNodesList = append(joinSinkNodesList, result.JoinSinkNodes().ToSeq()...)
	}
	joinSourceNodes := rt.SetOf(append(joinSourceNodesList, rt.Up[DependencyAnalysisNode](axiomJoinNodes)...)...)
	joinSinkNodes := rt.SetOf(append(joinSinkNodesList, rt.Up[DependencyAnalysisNode](axiomJoinNodes)...)...)

	getJoinNodesByJoinInfo := func(candidateNodes rt.Set[DependencyAnalysisNode], joinType *rt.EnumValue) rt.Map[rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue], rt.Set[DependencyAnalysisNode]] {
		acc := rt.NewMutMap[rt.Tuple2[silver.DependencyAnalysisSourceInfo, *rt.EnumValue], rt.Set[DependencyAnalysisNode]]()
		for _, node := range candidateNodes.ToSeq() {
			for _, joinInfo := range node.JoinInfos() {
				if rt.Equal(joinInfo.JoinType(), joinType) {
					key := rt.T2(joinInfo.SourceInfo(), joinInfo.EdgeType())
					acc.Put(key, acc.GetOrElse(key, func() rt.Set[DependencyAnalysisNode] {
						return rt.EmptySet[DependencyAnalysisNode]()
					}).Plus(node))
				}
			}
		}
		return acc.ToMap()
	}

	sourceNodesByJoinInfo := getJoinNodesByJoinInfo(joinSourceNodes, silver.JoinType.Source())
	sinkNodesByJoinInfo := getJoinNodesByJoinInfo(joinSinkNodes, silver.JoinType.Sink())

	sourceInfoToNodeIds := rt.EmptyMap[silver.DependencyAnalysisSourceInfo, rt.Set[int]]()
	for _, e := range rt.GroupBy(newGraph.GetNodes().ToSeq(), func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	}).Entries() {
		sourceInfoToNodeIds = sourceInfoToNodeIds.Updated(e.F1, dependencyGraphJoinerIds(rt.SetOf(e.F2...)))
	}
	intraMethodEdges := newGraph.GetIntraMethodEdges()

	for _, e := range sinkNodesByJoinInfo.Entries() {
		joinKey, sinkNodes := e.F1, e.F2
		matchingSourceNodes := sourceNodesByJoinInfo.GetOrElse(joinKey, func() rt.Set[DependencyAnalysisNode] {
			return rt.EmptySet[DependencyAnalysisNode]()
		})
		j.addEdgesConnectingMethods(newGraph, joinKey.F2, matchingSourceNodes, sinkNodes, sourceInfoToNodeIds, intraMethodEdges)
	}

	return NewFinalGraphInterpreter(j.name, newGraph, rt.FlatMap(j.memberResults.ToSeq(), func(r *IntraproceduralGraphResult) []*Failure {
		return r.Errors()
	}))
}

func (j *DependencyGraphJoiner) addEdgesConnectingMethods(newGraph *DependencyGraph[*Final], edgeType *rt.EnumValue, sourceNodes rt.Set[DependencyAnalysisNode],
	sinkNodes rt.Set[DependencyAnalysisNode], sourceInfoToNodeIds rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[int]],
	intraMethodEdges rt.Map[int, rt.Set[int]]) {
	if rt.Equal(edgeType, silver.EdgeType.Up()) {
		// Preconditions are connected to the dependencies required to prove them at all call sites. However, they do not depend on the calls themselves.
		var directDepsOfSources []int
		for _, t := range rt.GroupBy(sourceNodes.ToSeq(), func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
			return n.SourceInfo()
		}).Entries() {
			directDepsOfSources = append(directDepsOfSources, j.getDirectIntraMethodDependencies(dependencyGraphJoinerIds(rt.SetOf(t.F2...)), sourceInfoToNodeIds.Apply(t.F1), intraMethodEdges).ToSeq()...)
		}
		newGraph.AddEdgesConnectingMethodsUpwards2(rt.SetOf(directDepsOfSources...), dependencyGraphJoinerIds(sinkNodes))
	} else {
		newGraph.AddEdgesConnectingMethodsDownwards2(dependencyGraphJoinerIds(sourceNodes), dependencyGraphJoinerIds(sinkNodes))
	}
}

func (j *DependencyGraphJoiner) getDirectIntraMethodDependencies(initQueue rt.Set[int], allNodesWithSameSource rt.Set[int],
	intraMethodEdges rt.Map[int, rt.Set[int]]) rt.Set[int] {
	rt.Assert(initQueue.SubsetOf(allNodesWithSameSource), func() string {
		return fmt.Sprintf("Target ids do not all belong to sourceInfo %s", rt.Str(allNodesWithSameSource))
	})
	visited := rt.NewMutSet[int]()
	result := rt.NewMutSet[int]()
	queued := rt.NewMutSet(initQueue.ToSeq()...)
	queue := rt.NewBuffer(initQueue.ToSeq()...)
	for queue.NonEmpty() {
		curr := queue.Dequeue()
		newVisits := intraMethodEdges.GetOrElse(curr, func() rt.Set[int] { return rt.EmptySet[int]() }).Diff(visited.ToSet())
		newQueues := newVisits.Intersect(allNodesWithSameSource)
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

// dependencyGraphJoinerIds maps a set of nodes to the set of their ids (Scala `nodes.map(_.id)`).
func dependencyGraphJoinerIds(nodes rt.Set[DependencyAnalysisNode]) rt.Set[int] {
	return rt.SetOf(rt.Map1(nodes.ToSeq(), func(n DependencyAnalysisNode) int { return n.Id() })...)
}
