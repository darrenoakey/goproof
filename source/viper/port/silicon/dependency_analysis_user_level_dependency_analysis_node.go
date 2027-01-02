// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/UserLevelDependencyAnalysisNode.scala

package silicon

import (
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// UserLevelDependencyAnalysisNodeObjT holds the members of the Scala companion object UserLevelDependencyAnalysisNode.
type UserLevelDependencyAnalysisNodeObjT struct{ _ byte }

var UserLevelDependencyAnalysisNodeObj = &UserLevelDependencyAnalysisNodeObjT{}

// From is `def from(dependencyNodes: Iterable[DependencyAnalysisNode]): Set[UserLevelDependencyAnalysisNode]`.
func (o *UserLevelDependencyAnalysisNodeObjT) From(dependencyNodes []DependencyAnalysisNode) rt.Set[*UserLevelDependencyAnalysisNode] {
	var out []*UserLevelDependencyAnalysisNode
	for _, e := range rt.GroupBy(dependencyNodes, func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	}).Entries() {
		out = append(out, NewUserLevelDependencyAnalysisNode(e.F1, rt.SetOf(e.F2...)))
	}
	return rt.SetOf(out...)
}

// ExtractByAssumptionType is `def extractByAssumptionType(nodes: Set[UserLevelDependencyAnalysisNode], filterCriteria: OriginType => Boolean): Set[UserLevelDependencyAnalysisNode]`.
func (o *UserLevelDependencyAnalysisNodeObjT) ExtractByAssumptionType(nodes rt.Set[*UserLevelDependencyAnalysisNode], filterCriteria func(silver.OriginType) bool) rt.Set[*UserLevelDependencyAnalysisNode] {
	return nodes.Filter(func(node *UserLevelDependencyAnalysisNode) bool {
		return node.AssumptionTypes().Exists(filterCriteria)
	})
}

// MkUserLevelString is `def mkUserLevelString(nodes: Set[DependencyAnalysisNode], sep: String = "\n"): String`.
// Scala default arguments are passed explicitly by callers.
func (o *UserLevelDependencyAnalysisNodeObjT) MkUserLevelString(nodes rt.Set[DependencyAnalysisNode], sep string) string {
	sorted := rt.SortWith(o.From(nodes.ToSeq()).ToSeq(), func(a, b *UserLevelDependencyAnalysisNode) bool {
		// sortBy(n => (n.source.getLineNumber, n.source.toString)): Option ordering puts None before Some.
		la, lb := a.Source().GetLineNumber(), b.Source().GetLineNumber()
		if la.IsDefined() != lb.IsDefined() {
			return !la.IsDefined()
		}
		if la.IsDefined() && la.Get() != lb.Get() {
			return la.Get() < lb.Get()
		}
		return a.Source().String() < b.Source().String()
	})
	parts := rt.Map1(sorted, func(n *UserLevelDependencyAnalysisNode) string { return n.String() })
	return strings.Join(parts, sep)
}

// SetNodeOps is the value class `implicit class SetNodeOps(private val left: Set[UserLevelDependencyAnalysisNode]) extends AnyVal`.
// The implicit conversion is written out explicitly: callers use NewSetNodeOps(s).DiffBySource(r).
type SetNodeOps struct {
	left rt.Set[*UserLevelDependencyAnalysisNode]
}

// NewSetNodeOps is the conversion of a set of user-level nodes into SetNodeOps.
func NewSetNodeOps(left rt.Set[*UserLevelDependencyAnalysisNode]) *SetNodeOps {
	return &SetNodeOps{left: left}
}

// DiffBySource is `def diffBySource(right: Set[UserLevelDependencyAnalysisNode]): Set[UserLevelDependencyAnalysisNode]`.
func (s *SetNodeOps) DiffBySource(right rt.Set[*UserLevelDependencyAnalysisNode]) rt.Set[*UserLevelDependencyAnalysisNode] {
	sources := rt.SetOf(rt.Map1(right.ToSeq(), func(n *UserLevelDependencyAnalysisNode) rt.Tuple2[string, silver.Position] {
		return n.GroupingCondition()
	})...)
	return s.left.Filter(func(n *UserLevelDependencyAnalysisNode) bool {
		return !sources.Contains(n.GroupingCondition())
	})
}

// ToSourceSet is `def toSourceSet(): Set[DependencyAnalysisSourceInfo]`.
func (s *SetNodeOps) ToSourceSet() rt.Set[silver.DependencyAnalysisSourceInfo] {
	return rt.SetOf(rt.Map1(s.left.ToSeq(), func(n *UserLevelDependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.Source()
	})...)
}

// UserLevelDependencyAnalysisNode is the case class `UserLevelDependencyAnalysisNode(source: DependencyAnalysisSourceInfo, lowerLevelNodes: Set[DependencyAnalysisNode])`.
type UserLevelDependencyAnalysisNode struct {
	source          silver.DependencyAnalysisSourceInfo
	lowerLevelNodes rt.Set[DependencyAnalysisNode]

	lowLevelAssumptionNodes rt.Lazy[rt.Set[GeneralAssumptionNode]]
	lowLevelAssertionNodes  rt.Lazy[rt.Set[GeneralAssertionNode]]
	hasFailures             rt.Lazy[bool]
}

// NewUserLevelDependencyAnalysisNode is the constructor of UserLevelDependencyAnalysisNode.
func NewUserLevelDependencyAnalysisNode(source silver.DependencyAnalysisSourceInfo, lowerLevelNodes rt.Set[DependencyAnalysisNode]) *UserLevelDependencyAnalysisNode {
	return &UserLevelDependencyAnalysisNode{source: source, lowerLevelNodes: lowerLevelNodes}
}

// Source is the param val `source`.
func (x *UserLevelDependencyAnalysisNode) Source() silver.DependencyAnalysisSourceInfo {
	return x.source
}

// LowerLevelNodes is the param val `lowerLevelNodes`.
func (x *UserLevelDependencyAnalysisNode) LowerLevelNodes() rt.Set[DependencyAnalysisNode] {
	return x.lowerLevelNodes
}

// Position is `def position: Position = source.getPosition`.
func (x *UserLevelDependencyAnalysisNode) Position() silver.Position { return x.Source().GetPosition() }

// AssumptionTypes is `def assumptionTypes: Set[OriginType] = lowLevelAssumptionNodes.map(_.originType)`.
func (x *UserLevelDependencyAnalysisNode) AssumptionTypes() rt.Set[silver.OriginType] {
	return rt.SetOf(rt.Map1(x.LowLevelAssumptionNodes().ToSeq(), func(n GeneralAssumptionNode) silver.OriginType {
		return n.OriginType()
	})...)
}

// AssertionTypes is `def assertionTypes: Set[OriginType] = lowLevelAssertionNodes.map(_.originType)`.
func (x *UserLevelDependencyAnalysisNode) AssertionTypes() rt.Set[silver.OriginType] {
	return rt.SetOf(rt.Map1(x.LowLevelAssertionNodes().ToSeq(), func(n GeneralAssertionNode) silver.OriginType {
		return n.OriginType()
	})...)
}

// LowLevelAssumptionNodes is `lazy val lowLevelAssumptionNodes: Set[GeneralAssumptionNode] = lowerLevelNodes.collect { case node: GeneralAssumptionNode => node }`.
func (x *UserLevelDependencyAnalysisNode) LowLevelAssumptionNodes() rt.Set[GeneralAssumptionNode] {
	return x.lowLevelAssumptionNodes.Get(func() rt.Set[GeneralAssumptionNode] {
		return rt.SetOf(rt.CollectType[GeneralAssumptionNode](x.lowerLevelNodes.ToSeq())...)
	})
}

// LowLevelAssertionNodes is `lazy val lowLevelAssertionNodes: Set[GeneralAssertionNode] = lowerLevelNodes.collect { case node: GeneralAssertionNode => node }`.
func (x *UserLevelDependencyAnalysisNode) LowLevelAssertionNodes() rt.Set[GeneralAssertionNode] {
	return x.lowLevelAssertionNodes.Get(func() rt.Set[GeneralAssertionNode] {
		return rt.SetOf(rt.CollectType[GeneralAssertionNode](x.lowerLevelNodes.ToSeq())...)
	})
}

// HasFailures is `lazy val hasFailures: Boolean = lowLevelAssertionNodes.exists(_.hasFailed)`.
func (x *UserLevelDependencyAnalysisNode) HasFailures() bool {
	return x.hasFailures.Get(func() bool {
		return x.LowLevelAssertionNodes().Exists(func(n GeneralAssertionNode) bool {
			return n.HasFailed()
		})
	})
}

// String is `override def toString: String = source.toString`.
func (x *UserLevelDependencyAnalysisNode) String() string { return x.Source().String() }

// GroupingCondition is `def groupingCondition: (String, Position) = (source.toString, position)`.
func (x *UserLevelDependencyAnalysisNode) GroupingCondition() rt.Tuple2[string, silver.Position] {
	return rt.T2(x.Source().String(), x.Position())
}

func (x *UserLevelDependencyAnalysisNode) ProductPrefix() string {
	return "UserLevelDependencyAnalysisNode"
}
func (x *UserLevelDependencyAnalysisNode) ProductElements() []any {
	return []any{x.source, x.lowerLevelNodes}
}

// CompactUserLevelDependencyAnalysisNode is the case class `CompactUserLevelDependencyAnalysisNode(source: DependencyAnalysisSourceInfo,
// assumptionTypes: Set[OriginType], assertionTypes: Set[OriginType], hasFailures: Boolean)`.
type CompactUserLevelDependencyAnalysisNode struct {
	source          silver.DependencyAnalysisSourceInfo
	assumptionTypes rt.Set[silver.OriginType]
	assertionTypes  rt.Set[silver.OriginType]
	hasFailures     bool
}

// NewCompactUserLevelDependencyAnalysisNode is the constructor of CompactUserLevelDependencyAnalysisNode.
func NewCompactUserLevelDependencyAnalysisNode(source silver.DependencyAnalysisSourceInfo, assumptionTypes rt.Set[silver.OriginType],
	assertionTypes rt.Set[silver.OriginType], hasFailures bool) *CompactUserLevelDependencyAnalysisNode {
	return &CompactUserLevelDependencyAnalysisNode{source: source, assumptionTypes: assumptionTypes, assertionTypes: assertionTypes, hasFailures: hasFailures}
}

// Source is the param val `source`.
func (x *CompactUserLevelDependencyAnalysisNode) Source() silver.DependencyAnalysisSourceInfo {
	return x.source
}

// AssumptionTypes is the param val `assumptionTypes`.
func (x *CompactUserLevelDependencyAnalysisNode) AssumptionTypes() rt.Set[silver.OriginType] {
	return x.assumptionTypes
}

// AssertionTypes is the param val `assertionTypes`.
func (x *CompactUserLevelDependencyAnalysisNode) AssertionTypes() rt.Set[silver.OriginType] {
	return x.assertionTypes
}

// HasFailures is the param val `hasFailures`.
func (x *CompactUserLevelDependencyAnalysisNode) HasFailures() bool { return x.hasFailures }

// Position is `def position: Position = source.getPosition`.
func (x *CompactUserLevelDependencyAnalysisNode) Position() silver.Position {
	return x.Source().GetPosition()
}

func (x *CompactUserLevelDependencyAnalysisNode) ProductPrefix() string {
	return "CompactUserLevelDependencyAnalysisNode"
}
func (x *CompactUserLevelDependencyAnalysisNode) ProductElements() []any {
	return []any{x.source, x.assumptionTypes, x.assertionTypes, x.hasFailures}
}
