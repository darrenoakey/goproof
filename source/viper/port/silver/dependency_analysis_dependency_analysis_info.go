// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/dependencyAnalysis/DependencyAnalysisInfo.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// DependencyAnalysisAnnotationsT is the object DependencyAnalysisAnnotations.
type DependencyAnalysisAnnotationsT struct{ _ byte }

var DependencyAnalysisAnnotations = &DependencyAnalysisAnnotationsT{}

// EnableDependencyAnalysisKey is the key of the `AnnotationInfo` that enables (`"true"`) or disables (`"false"`) the dependency analysis for a member.
func (*DependencyAnalysisAnnotationsT) EnableDependencyAnalysisKey() string {
	return "enableDependencyAnalysis"
}

// DependencyTypeInfoObjT is the object DependencyTypeInfo.
type DependencyTypeInfoObjT struct{ _ byte }

var DependencyTypeInfoObj = &DependencyTypeInfoObjT{}

// GetDependencyTypeInfo is DependencyTypeInfo.getDependencyTypeInfo.
func (*DependencyTypeInfoObjT) GetDependencyTypeInfo(stmt Stmt) *DependencyTypeInfo {
	var depType *DependencyType
	switch stmt.(type) {
	case *MethodCall:
		depType = OriginType_MethodCallObj.AsDepType()
	case *NewStmt, AbstractAssign:
		depType = SourceCode.AsDepType()
	case *Exhale, *Assert, *Refute:
		depType = DependencyTypeObj.ExplicitAssertion()
	case *Inhale, *Assume:
		depType = DependencyTypeObj.ExplicitAssumption()
	case *Fold, *Unfold, *Package, *Apply:
		depType = Rewrite.AsDepType()
	case *Quasihavoc, *Quasihavocall:
		depType = SourceCode.AsDepType()
	default:
		depType = Unknown.AsDepType() // other statements do not introduce assumptions or are composed of statements that we already covered. We can ignore these.
	}
	return NewDependencyTypeInfo(depType)
}

// GetInternalDepTypeInfo is DependencyTypeInfo.getInternalDepTypeInfo.
func (*DependencyTypeInfoObjT) GetInternalDepTypeInfo() *DependencyTypeInfo {
	return NewDependencyTypeInfo(DependencyTypeObj.Apply(InternalObj))
}

// DependencyTypeInfo is the case class DependencyTypeInfo(dependencyType).
type DependencyTypeInfo struct {
	dependencyType *DependencyType
    sourceAssumeFalseOwner *DependencyTypeInfo
}

func NewDependencyTypeInfo(dependencyType *DependencyType) *DependencyTypeInfo {
	return &DependencyTypeInfo{dependencyType: dependencyType}
}

func (*DependencyTypeInfo) Is_Info()                          {}
func (x *DependencyTypeInfo) DependencyType() *DependencyType { return x.dependencyType }
func (*DependencyTypeInfo) Comment() []string                 { return nil }
func (*DependencyTypeInfo) IsCached() bool                    { return false }
func (*DependencyTypeInfo) ProductPrefix() string             { return "DependencyTypeInfo" }
func (x *DependencyTypeInfo) ProductElements() []any {
	return []any{x.dependencyType}
}

// JoinTypeT is the object JoinType extends Enumeration.
type JoinTypeT struct {
	rt.Enumeration
    sourceDependencyEnum *sourceDependencyEnumeration
    sourceDependencyNativeAccessed bool
	source *rt.EnumValue
	sink   *rt.EnumValue
}

// JoinType is the enumeration of join types.
var JoinType = newJoinTypeT()

func newJoinTypeT() *JoinTypeT {
	x := &JoinTypeT{}
	x.source = x.Enumeration.NewValue("Source")
	x.sink = x.Enumeration.NewValue("Sink")
	return x
}

// JoinTypeValue is the type alias JoinType = Value.
type JoinTypeValue = *rt.EnumValue

func (x *JoinTypeT) Source() JoinTypeValue { x.requireOrdinaryDependencyEnum();return x.source }
func (x *JoinTypeT) Sink() JoinTypeValue { x.requireOrdinaryDependencyEnum();return x.sink }

// EdgeTypeT is the object EdgeType extends Enumeration.
//
// Up = moving up the call graph, e.g. from precondition to all calls to its method
// Down = moving down the call graph, e.g. from method call to the method's postcondition
type EdgeTypeT struct {
	rt.Enumeration
    sourceDependencyEnum *sourceDependencyEnumeration
    sourceDependencyNativeAccessed bool
	up   *rt.EnumValue
	down *rt.EnumValue
}

// EdgeType is the enumeration of edge types.
var EdgeType = newEdgeTypeT()

func newEdgeTypeT() *EdgeTypeT {
	x := &EdgeTypeT{}
	x.up = x.Enumeration.NewValue("Up")
	x.down = x.Enumeration.NewValue("Down")
	return x
}

// EdgeTypeValue is the type alias EdgeType = Value.
type EdgeTypeValue = *rt.EnumValue

func (x *EdgeTypeT) Up() EdgeTypeValue { x.requireOrdinaryDependencyEnum();return x.up }
func (x *EdgeTypeT) Down() EdgeTypeValue { x.requireOrdinaryDependencyEnum();return x.down }

// Represent the piece of information to be stored in dependency nodes in order to join dependency graphs of
// individual verification components. Nodes with matching join information are connected by an interprocedural edge.
//
// For example, method calls and the method's pre/postconditions are joined by attaching join info to the AST nodes accordingly.
type DependencyAnalysisJoinInfo interface {
	Info
	Is_DependencyAnalysisJoinInfo()
	JoinType() JoinTypeValue
}

// DependencyAnalysisJoinInfoBase holds the default members of the trait.
type DependencyAnalysisJoinInfoBase struct{ rt.SelfHolder }

func (*DependencyAnalysisJoinInfoBase) Is_DependencyAnalysisJoinInfo() {}
func (*DependencyAnalysisJoinInfoBase) Comment() []string              { return nil }
func (*DependencyAnalysisJoinInfoBase) IsCached() bool                 { return false }

// Temporary placeholder indicating that the source info of this join is determined later on (i.e. by the most specific source info).
// It should always be transformed to another type of join info before creating a dependency node.
type EvalStackDependencyAnalysisJoin struct {
 sourceEvalStackJoin *sourceEvalStackJoinOwner
	DependencyAnalysisJoinInfoBase
	joinType JoinTypeValue
	edgeType EdgeTypeValue
}

func NewEvalStackDependencyAnalysisJoin(joinType JoinTypeValue, edgeType EdgeTypeValue) *EvalStackDependencyAnalysisJoin {
 if JoinType.sourceDependencyEnum!=nil||EdgeType.sourceDependencyEnum!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source EvalStackDependencyAnalysisJoin native constructor held"})}
	x := &EvalStackDependencyAnalysisJoin{joinType: joinType, edgeType: edgeType}
	x.InitSelf(x)
	return x
}

func (x *EvalStackDependencyAnalysisJoin) Is_Info()                {}
func (x *EvalStackDependencyAnalysisJoin) JoinType() JoinTypeValue { x.requireOrdinaryEvalStackJoin();return x.joinType }
func (x *EvalStackDependencyAnalysisJoin) EdgeType() EdgeTypeValue { x.requireOrdinaryEvalStackJoin();return x.edgeType }
func (*EvalStackDependencyAnalysisJoin) ProductPrefix() string {
	return "EvalStackDependencyAnalysisJoin"
}
func (x *EvalStackDependencyAnalysisJoin) ProductElements() []any {
 x.requireOrdinaryEvalStackJoin()
	return []any{x.joinType, x.edgeType}
}

// @param sourceInfo a piece of information used to determine the join edges
// @param joinType indicates whether the node is the source or sink of the joining edge
// @param edgeType indicates the type of edge
// @param assertOnly if set to true, this join info is only added to assertion nodes. If set to false, it is added to all nodes.
//
// Dependency nodes having join infos with identical source info and edge type are to be connected by an edge.
type SimpleDependencyAnalysisJoin struct {
    sourceSiliconJoin *sourceSiliconDependencyJoinOwner
	DependencyAnalysisJoinInfoBase
	sourceInfo DependencyAnalysisSourceInfo
	joinType   JoinTypeValue
	edgeType   EdgeTypeValue
	assertOnly bool
}

func NewSimpleDependencyAnalysisJoin(sourceInfo DependencyAnalysisSourceInfo, joinType JoinTypeValue, edgeType EdgeTypeValue, assertOnly bool) *SimpleDependencyAnalysisJoin {
    if ScopedSourceSiliconDependencySourceInfoKnown(sourceInfo)||JoinType.sourceDependencyEnum!=nil||EdgeType.sourceDependencyEnum!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source SimpleDependencyAnalysisJoin native constructor held"})}
	x := &SimpleDependencyAnalysisJoin{sourceInfo: sourceInfo, joinType: joinType, edgeType: edgeType, assertOnly: assertOnly}
	x.InitSelf(x)
	return x
}

func (*SimpleDependencyAnalysisJoin) Is_Info() {}
func (x *SimpleDependencyAnalysisJoin) SourceInfo() DependencyAnalysisSourceInfo { x.requireSourceSiliconJoin();return x.sourceInfo }
func (x *SimpleDependencyAnalysisJoin) JoinType() JoinTypeValue { if x.sourceSiliconJoin!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source SimpleDependencyAnalysisJoin raw enum held"})};return x.joinType }
func (x *SimpleDependencyAnalysisJoin) EdgeType() EdgeTypeValue { if x.sourceSiliconJoin!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source SimpleDependencyAnalysisJoin raw enum held"})};return x.edgeType }
func (x *SimpleDependencyAnalysisJoin) AssertOnly() bool { x.requireSourceSiliconJoin();return x.assertOnly }
func (*SimpleDependencyAnalysisJoin) ProductPrefix() string {
	return "SimpleDependencyAnalysisJoin"
}
func (x *SimpleDependencyAnalysisJoin) ProductElements() []any {
    if x.sourceSiliconJoin!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source SimpleDependencyAnalysisJoin raw product held"})}
	return []any{x.sourceInfo, x.joinType, x.edgeType, x.assertOnly}
}

//  The merge infos are one of the main measures to make the analysis more precise. It indicates which edges, that are not already discovered through
//  UNSAT cores, are added to intra-procedural graphs. All nodes with the same merge info are interconnected, i.e. all its assumption nodes depend on (= have an edge to)
//  all its assertion nodes.
//
//  By default, the merge info is identical to the source info. However, we can control this behavior
//  by setting custom merge infos. Nodes can have arbitrarily many merge infos, e.g. some nodes have merge info A, some have B,
//  and some have both thus connecting nodes with only A and B in a controlled manner.
//
//  Dependency nodes with NoDependencyAnalysisMerge() are ignored, e.g. no edges to/from them are added during the finalization phase of the intraprocedural graph.
//  We mainly use it for internal nodes, e.g. infeasibility nodes.
//
//  An example usage of custom merge infos can be found for field assignments (DefaultHeapSupportRules.execFieldAssign).
type DependencyAnalysisMergeInfo interface {
	Info
	Is_DependencyAnalysisMergeInfo()
	IsMerge() bool
}

// DependencyAnalysisMergeInfoBase holds the default members of the trait.
type DependencyAnalysisMergeInfoBase struct{ rt.SelfHolder }

func (*DependencyAnalysisMergeInfoBase) Is_DependencyAnalysisMergeInfo() {}
func (*DependencyAnalysisMergeInfoBase) Comment() []string               { return nil }
func (*DependencyAnalysisMergeInfoBase) IsCached() bool                  { return false }

// NoDependencyAnalysisMerge indicates that no edge should be added.
type NoDependencyAnalysisMerge struct {
	DependencyAnalysisMergeInfoBase
	_ byte
}

func NewNoDependencyAnalysisMerge() *NoDependencyAnalysisMerge {
	x := &NoDependencyAnalysisMerge{}
	x.InitSelf(x)
	return x
}

func (*NoDependencyAnalysisMerge) Is_Info()      {}
func (*NoDependencyAnalysisMerge) IsMerge() bool { return false }
func (*NoDependencyAnalysisMerge) ProductPrefix() string {
	return "NoDependencyAnalysisMerge"
}
func (*NoDependencyAnalysisMerge) ProductElements() []any { return nil }
func (*NoDependencyAnalysisMerge) String() string { return "NoDependencyAnalysisMerge()" }

// SimpleDependencyAnalysisMerge is the case class SimpleDependencyAnalysisMerge(sourceInfo).
type SimpleDependencyAnalysisMerge struct {
	DependencyAnalysisMergeInfoBase
	sourceInfo DependencyAnalysisSourceInfo
}

func NewSimpleDependencyAnalysisMerge(sourceInfo DependencyAnalysisSourceInfo) *SimpleDependencyAnalysisMerge {
	x := &SimpleDependencyAnalysisMerge{sourceInfo: sourceInfo}
	x.InitSelf(x)
	return x
}

func (*SimpleDependencyAnalysisMerge) Is_Info() {}
func (x *SimpleDependencyAnalysisMerge) SourceInfo() DependencyAnalysisSourceInfo {
	return x.sourceInfo
}
func (*SimpleDependencyAnalysisMerge) IsMerge() bool { return true }
func (*SimpleDependencyAnalysisMerge) ProductPrefix() string {
	return "SimpleDependencyAnalysisMerge"
}
func (x *SimpleDependencyAnalysisMerge) ProductElements() []any {
	return []any{x.sourceInfo}
}

// CompositeDependencyAnalysisMergeInfo is the case class
// CompositeDependencyAnalysisMergeInfo(sourceInfo1, sourceInfo2).
type CompositeDependencyAnalysisMergeInfo struct {
	DependencyAnalysisMergeInfoBase
	sourceInfo1 DependencyAnalysisSourceInfo
	sourceInfo2 DependencyAnalysisSourceInfo
}

func NewCompositeDependencyAnalysisMergeInfo(sourceInfo1 DependencyAnalysisSourceInfo, sourceInfo2 DependencyAnalysisSourceInfo) *CompositeDependencyAnalysisMergeInfo {
	x := &CompositeDependencyAnalysisMergeInfo{sourceInfo1: sourceInfo1, sourceInfo2: sourceInfo2}
	x.InitSelf(x)
	return x
}

func (*CompositeDependencyAnalysisMergeInfo) Is_Info() {}
func (x *CompositeDependencyAnalysisMergeInfo) SourceInfo1() DependencyAnalysisSourceInfo {
	return x.sourceInfo1
}
func (x *CompositeDependencyAnalysisMergeInfo) SourceInfo2() DependencyAnalysisSourceInfo {
	return x.sourceInfo2
}
func (*CompositeDependencyAnalysisMergeInfo) IsMerge() bool { return true }
func (*CompositeDependencyAnalysisMergeInfo) ProductPrefix() string {
	return "CompositeDependencyAnalysisMergeInfo"
}
func (x *CompositeDependencyAnalysisMergeInfo) ProductElements() []any {
	return []any{x.sourceInfo1, x.sourceInfo2}
}

// DependencyAnalysisMergeInfoObjT is the object DependencyAnalysisMergeInfo.
type DependencyAnalysisMergeInfoObjT struct{ _ byte }

var DependencyAnalysisMergeInfoObj = &DependencyAnalysisMergeInfoObjT{}

// AttachExpMergeInfo is DependencyAnalysisMergeInfo.attachExpMergeInfo(exps, sourceInfo2).
func (o *DependencyAnalysisMergeInfoObjT) AttachExpMergeInfo(exps []Exp, sourceInfo2 rt.Option[DependencyAnalysisSourceInfo]) []Exp {
	return rt.Map1(exps, func(e Exp) Exp { return o.AttachExpMergeInfo2(e, sourceInfo2) })
}

// AttachExpMergeInfo2 is DependencyAnalysisMergeInfo.attachExpMergeInfo(exp, sourceInfo2).
func (o *DependencyAnalysisMergeInfoObjT) AttachExpMergeInfo2(exp Exp, sourceInfo2 rt.Option[DependencyAnalysisSourceInfo]) Exp {
	expSourceInfo := DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(exp)
	return o.AttachExpMergeInfo4(exp, expSourceInfo, sourceInfo2)
}

// AttachExpMergeInfo3 is DependencyAnalysisMergeInfo.attachExpMergeInfo(exp, mergeInfo).
func (*DependencyAnalysisMergeInfoObjT) AttachExpMergeInfo3(exp Exp, mergeInfo DependencyAnalysisMergeInfo) Exp {
	return exp.WithMeta(rt.T3[Position, Info, ErrorTrafo](exp.Pos(), MakeInfoPair.Apply(mergeInfo, exp.Info()), exp.ErrT())).(Exp)
}

// AttachExpMergeInfo4 is DependencyAnalysisMergeInfo.attachExpMergeInfo(exp, sourceInfo1, sourceInfo2).
func (o *DependencyAnalysisMergeInfoObjT) AttachExpMergeInfo4(exp Exp, sourceInfo1 DependencyAnalysisSourceInfo, sourceInfo2 rt.Option[DependencyAnalysisSourceInfo]) Exp {
	var mergeInfo DependencyAnalysisMergeInfo
	if sourceInfo2.IsDefined() {
		mergeInfo = NewCompositeDependencyAnalysisMergeInfo(sourceInfo1, sourceInfo2.Get())
	} else {
		mergeInfo = NewSimpleDependencyAnalysisMerge(sourceInfo1)
	}
	return exp.WithMeta(rt.T3[Position, Info, ErrorTrafo](exp.Pos(), MakeInfoPair.Apply(mergeInfo, exp.Info()), exp.ErrT())).(Exp)
}

// Sometimes we need to enforce the creation of assertion or assumption nodes because they might not be created automatically due to encoding details.
// By attaching an appropriate AdditionalDependencyNodeInfo to the node's info field, the creation of a corresponding node is enforced.
//
// For example, upcasts in Gobra require an implementation proof. This proof is encoded as a dedicated method but the connection to the upcast
// is not apparent in the resulting Viper program. The upcast might not introduce an assertion node at all. In this case, we attach an
// AdditionalAssertionNode to the Viper node's info field. (We also attach join infos to encode the connection to the implementation proof.)
type AdditionalDependencyNodeInfo interface {
	Info
	Is_AdditionalDependencyNodeInfo()
}

// AdditionalDependencyNodeInfoBase holds the default members of the trait.
type AdditionalDependencyNodeInfoBase struct{ rt.SelfHolder }

func (*AdditionalDependencyNodeInfoBase) Is_AdditionalDependencyNodeInfo() {}
func (*AdditionalDependencyNodeInfoBase) Comment() []string                { return nil }
func (*AdditionalDependencyNodeInfoBase) IsCached() bool                   { return false }

// AdditionalAssertionNode is the case class AdditionalAssertionNode().
type AdditionalAssertionNode struct {
	AdditionalDependencyNodeInfoBase
	_ byte
}

func NewAdditionalAssertionNode() *AdditionalAssertionNode {
	x := &AdditionalAssertionNode{}
	x.InitSelf(x)
	return x
}

func (*AdditionalAssertionNode) Is_Info()               {}
func (*AdditionalAssertionNode) ProductPrefix() string  { return "AdditionalAssertionNode" }
func (*AdditionalAssertionNode) ProductElements() []any { return nil }
func (*AdditionalAssertionNode) String() string         { return "AdditionalAssertionNode()" }

// AdditionalAssumptionNode is the case class AdditionalAssumptionNode().
type AdditionalAssumptionNode struct {
	AdditionalDependencyNodeInfoBase
	_ byte
}

func NewAdditionalAssumptionNode() *AdditionalAssumptionNode {
	x := &AdditionalAssumptionNode{}
	x.InitSelf(x)
	return x
}

func (*AdditionalAssumptionNode) Is_Info()               {}
func (*AdditionalAssumptionNode) ProductPrefix() string  { return "AdditionalAssumptionNode" }
func (*AdditionalAssumptionNode) ProductElements() []any { return nil }
func (*AdditionalAssumptionNode) String() string         { return "AdditionalAssumptionNode()" }
