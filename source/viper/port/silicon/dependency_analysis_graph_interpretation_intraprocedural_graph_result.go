// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/graphInterpretation/IntraproceduralGraphResult.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// IntraproceduralGraphResult is the outcome of analyzing a single member, which is the input for joining the graphs of all members.
type IntraproceduralGraphResult struct {
	graph  ReadOnlyDependencyGraph[*IntraProcedural]
	errors []*Failure
	member silver.Member

	joinCandidates_ rt.Lazy[rt.Set[DependencyAnalysisNode]]
	joinSinkNodes   rt.Lazy[rt.Set[DependencyAnalysisNode]]
	joinSourceNodes rt.Lazy[rt.Set[DependencyAnalysisNode]]
}

// NewIntraproceduralGraphResult is the constructor of IntraproceduralGraphResult.
func NewIntraproceduralGraphResult(graph ReadOnlyDependencyGraph[*IntraProcedural], errors []*Failure, member silver.Member) *IntraproceduralGraphResult {
	return &IntraproceduralGraphResult{graph: graph, errors: errors, member: member}
}

// Graph is the val `graph`.
func (x *IntraproceduralGraphResult) Graph() ReadOnlyDependencyGraph[*IntraProcedural] {
	return x.graph
}

// Errors is the val `errors`.
func (x *IntraproceduralGraphResult) Errors() []*Failure { return x.errors }

// Member is the val `member`.
func (x *IntraproceduralGraphResult) Member() silver.Member { return x.member }

// joinCandidates is `private lazy val joinCandidates: Set[DependencyAnalysisNode] = graph.getNodes.filter(_.joinInfos.nonEmpty)`.
func (x *IntraproceduralGraphResult) joinCandidates() rt.Set[DependencyAnalysisNode] {
	return x.joinCandidates_.Get(func() rt.Set[DependencyAnalysisNode] {
		return x.graph.GetNodes().Filter(func(n DependencyAnalysisNode) bool {
			return len(n.JoinInfos()) > 0
		})
	})
}

// JoinSinkNodes is `lazy val joinSinkNodes: Set[DependencyAnalysisNode] = joinCandidates.filter(_.joinInfos.exists(_.joinType.equals(JoinType.Sink)))`.
func (x *IntraproceduralGraphResult) JoinSinkNodes() rt.Set[DependencyAnalysisNode] {
	return x.joinSinkNodes.Get(func() rt.Set[DependencyAnalysisNode] {
		return x.joinCandidates().Filter(func(n DependencyAnalysisNode) bool {
			return rt.Exists(n.JoinInfos(), func(j *silver.SimpleDependencyAnalysisJoin) bool {
				return rt.Equal(j.JoinType(), silver.JoinType.Sink())
			})
		})
	})
}

// JoinSourceNodes is `lazy val joinSourceNodes: Set[DependencyAnalysisNode] = joinCandidates.filter(_.joinInfos.exists(_.joinType.equals(JoinType.Source)))`.
func (x *IntraproceduralGraphResult) JoinSourceNodes() rt.Set[DependencyAnalysisNode] {
	return x.joinSourceNodes.Get(func() rt.Set[DependencyAnalysisNode] {
		return x.joinCandidates().Filter(func(n DependencyAnalysisNode) bool {
			return rt.Exists(n.JoinInfos(), func(j *silver.SimpleDependencyAnalysisJoin) bool {
				return rt.Equal(j.JoinType(), silver.JoinType.Source())
			})
		})
	})
}
