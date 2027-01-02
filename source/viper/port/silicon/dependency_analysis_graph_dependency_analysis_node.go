// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/graph/DependencyAnalysisNode.scala

package silicon

import (
	"strconv"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// NodeMetadata is the case class
//
//	NodeMetadata(sourceInfo: DependencyAnalysisSourceInfo, originType: OriginType, mergeInfo: DependencyAnalysisMergeInfo,
//	             joinInfos: List[SimpleDependencyAnalysisJoin], memberStr: String)
//
// The information shared by all nodes that describes where a node comes from.
//
// @param sourceInfo    Stores information about which source code statement / expression created this node.
//
//	This information is crucial to lift lower-level graphs to higher-level graphs and to present
//	user-readable dependency results.
//
// @param originType    The assumption / assertion type of the node which is heavily used in dependency graph queries
//
//	to filter nodes, for example, to only present explicit assumptions.
//
// @param mergeInfo     The merge info determines which nodes should be "merged" when lifting the graph to the user level.
//
//	In reality, the nodes are connected by edges instead and are only partially merged.
//
// @param joinInfos     The join infos specify how the node should be joined with nodes of other verification component's graphs.
// @param memberStr     The program member (method, function) that the node belongs to
type NodeMetadata struct {
	sourceInfo silver.DependencyAnalysisSourceInfo
	originType silver.OriginType
	mergeInfo  silver.DependencyAnalysisMergeInfo
	joinInfos  []*silver.SimpleDependencyAnalysisJoin
	memberStr  string
}

// NewNodeMetadata is the constructor of NodeMetadata.
func NewNodeMetadata(sourceInfo silver.DependencyAnalysisSourceInfo, originType silver.OriginType, mergeInfo silver.DependencyAnalysisMergeInfo,
	joinInfos []*silver.SimpleDependencyAnalysisJoin, memberStr string) *NodeMetadata {
	return &NodeMetadata{sourceInfo: sourceInfo, originType: originType, mergeInfo: mergeInfo, joinInfos: joinInfos, memberStr: memberStr}
}

// SourceInfo is the param val `sourceInfo`.
func (x *NodeMetadata) SourceInfo() silver.DependencyAnalysisSourceInfo { return x.sourceInfo }

// OriginType is the param val `originType`.
func (x *NodeMetadata) OriginType() silver.OriginType { return x.originType }

// MergeInfo is the param val `mergeInfo`.
func (x *NodeMetadata) MergeInfo() silver.DependencyAnalysisMergeInfo { return x.mergeInfo }

// JoinInfos is the param val `joinInfos`.
func (x *NodeMetadata) JoinInfos() []*silver.SimpleDependencyAnalysisJoin { return x.joinInfos }

// MemberStr is the param val `memberStr`.
func (x *NodeMetadata) MemberStr() string { return x.memberStr }

func (x *NodeMetadata) ProductPrefix() string { return "NodeMetadata" }
func (x *NodeMetadata) ProductElements() []any {
	return []any{x.sourceInfo, x.originType, x.mergeInfo, x.joinInfos, x.memberStr}
}

// NodeMetadataObjT holds the members of the Scala companion object NodeMetadata.
type NodeMetadataObjT struct{ _ byte }

var NodeMetadataObj = &NodeMetadataObjT{}

// ForAssumption is `def forAssumption(analysisInfos: AnalysisInfos, memberStr: String): NodeMetadata`.
func (o *NodeMetadataObjT) ForAssumption(analysisInfos AnalysisInfos, memberStr string) *NodeMetadata {
	return NewNodeMetadata(analysisInfos.GetSourceInfo(), analysisInfos.GetDependencyType().AssumptionType(), analysisInfos.GetMergeInfo(),
		rt.Filter(analysisInfos.GetJoinInfo(), func(j *silver.SimpleDependencyAnalysisJoin) bool {
			return !j.AssertOnly()
		}), memberStr)
}

// ForAssertion is `def forAssertion(analysisInfos: AnalysisInfos, memberStr: String): NodeMetadata`.
func (o *NodeMetadataObjT) ForAssertion(analysisInfos AnalysisInfos, memberStr string) *NodeMetadata {
	return NewNodeMetadata(analysisInfos.GetSourceInfo(), analysisInfos.GetDependencyType().AssertionType(), analysisInfos.GetMergeInfo(),
		analysisInfos.GetJoinInfo(), memberStr)
}

// DependencyAnalysisNode is the sealed trait of all dependency analysis nodes.
type DependencyAnalysisNode interface {
	Is_DependencyAnalysisNode()
	// Id is the unique node id, which is also given to the SMT solver such that unsat cores can be mapped back to dependency nodes.
	Id() int
	Metadata() *NodeMetadata
	// Term is the assumed or asserted Silicon term. Currently, only used for debugging purposes.
	Term() Term
	SourceInfo() silver.DependencyAnalysisSourceInfo
	OriginType() silver.OriginType
	MergeInfo() silver.DependencyAnalysisMergeInfo
	JoinInfos() []*silver.SimpleDependencyAnalysisJoin
	MemberStr() string
	GetUserLevelRepresentation() string
	// Some string representations, mainly used for debugging purposes.
	// The strings represented to users are obtained via sourceInfo.toString and do not contain any low-level information
	// about the node (such as the id or term).
	String() string
	GetNodeString() string
	// The tag identifying the type of this node in exported graphs.
	GetNodeType() string
}

// DependencyAnalysisNodeBase carries the concrete members of the trait DependencyAnalysisNode.
type DependencyAnalysisNodeBase struct {
	rt.SelfHolder
}

func (*DependencyAnalysisNodeBase) Is_DependencyAnalysisNode() {}

func (b *DependencyAnalysisNodeBase) node() DependencyAnalysisNode {
	return b.Self().(DependencyAnalysisNode)
}

// SourceInfo is `def sourceInfo: DependencyAnalysisSourceInfo = metadata.sourceInfo`.
func (b *DependencyAnalysisNodeBase) SourceInfo() silver.DependencyAnalysisSourceInfo {
	return b.node().Metadata().SourceInfo()
}

// OriginType is `def originType: OriginType = metadata.originType`.
func (b *DependencyAnalysisNodeBase) OriginType() silver.OriginType {
	return b.node().Metadata().OriginType()
}

// MergeInfo is `def mergeInfo: DependencyAnalysisMergeInfo = metadata.mergeInfo`.
func (b *DependencyAnalysisNodeBase) MergeInfo() silver.DependencyAnalysisMergeInfo {
	return b.node().Metadata().MergeInfo()
}

// JoinInfos is `def joinInfos: List[SimpleDependencyAnalysisJoin] = metadata.joinInfos`.
func (b *DependencyAnalysisNodeBase) JoinInfos() []*silver.SimpleDependencyAnalysisJoin {
	return b.node().Metadata().JoinInfos()
}

// MemberStr is `def memberStr: String = metadata.memberStr`.
func (b *DependencyAnalysisNodeBase) MemberStr() string {
	return b.node().Metadata().MemberStr()
}

// GetUserLevelRepresentation is `def getUserLevelRepresentation: String = sourceInfo.toString`.
func (b *DependencyAnalysisNodeBase) GetUserLevelRepresentation() string {
	return b.node().SourceInfo().String()
}

// String is `override def toString: String = id.toString + " | " + getNodeString + " | " + sourceInfo.toString`.
func (b *DependencyAnalysisNodeBase) String() string {
	n := b.node()
	return strconv.Itoa(n.Id()) + " | " + n.GetNodeString() + " | " + n.SourceInfo().String()
}

// GeneralAssumptionNode is the sealed trait `GeneralAssumptionNode extends DependencyAnalysisNode`.
type GeneralAssumptionNode interface {
	DependencyAnalysisNode
	Is_GeneralAssumptionNode()
}

// GeneralAssumptionNodeBase carries the concrete members of the trait GeneralAssumptionNode.
type GeneralAssumptionNodeBase struct {
	DependencyAnalysisNodeBase
}

func (*GeneralAssumptionNodeBase) Is_GeneralAssumptionNode() {}

// GetNodeType is `override def getNodeType: String = "Assumption"`.
func (*GeneralAssumptionNodeBase) GetNodeType() string { return "Assumption" }

// GeneralAssertionNode is the sealed trait `GeneralAssertionNode extends DependencyAnalysisNode`.
type GeneralAssertionNode interface {
	DependencyAnalysisNode
	Is_GeneralAssertionNode()
	HasFailed() bool
	// GetAssertFailedNode returns a copy of the current node (including the id!) but with hasFailed set to true.
	GetAssertFailedNode() GeneralAssertionNode
}

// GeneralAssertionNodeBase carries the concrete members of the trait GeneralAssertionNode.
type GeneralAssertionNodeBase struct {
	DependencyAnalysisNodeBase
}

func (*GeneralAssertionNodeBase) Is_GeneralAssertionNode() {}

// GetNodeType is `override def getNodeType: String = "Assertion"`.
func (*GeneralAssertionNodeBase) GetNodeType() string { return "Assertion" }

// ChunkAnalysisInfo is the trait `ChunkAnalysisInfo` (this is not strictly needed anymore but storing the chunk and label node is useful for debugging purposes).
type ChunkAnalysisInfo interface {
	Is_ChunkAnalysisInfo()
	Chunk() Chunk
	LabelNode() *LabelNode
}

// SimpleAssumptionNode is the case class `SimpleAssumptionNode(id: Int, term: Term, description: Option[String], metadata: NodeMetadata)`.
type SimpleAssumptionNode struct {
	GeneralAssumptionNodeBase
	id          int
	term        Term
	description rt.Option[string]
	metadata    *NodeMetadata
}

// NewSimpleAssumptionNode is the constructor of SimpleAssumptionNode.
func NewSimpleAssumptionNode(id int, term Term, description rt.Option[string], metadata *NodeMetadata) *SimpleAssumptionNode {
	x := &SimpleAssumptionNode{id: id, term: term, description: description, metadata: metadata}
	x.InitSelf(x)
	return x
}

// Id is the param val `id`.
func (x *SimpleAssumptionNode) Id() int { return x.id }

// Term is the param val `term`.
func (x *SimpleAssumptionNode) Term() Term { return x.term }

// Description is the param val `description`.
func (x *SimpleAssumptionNode) Description() rt.Option[string] { return x.description }

// Metadata is the param val `metadata`.
func (x *SimpleAssumptionNode) Metadata() *NodeMetadata { return x.metadata }

// GetNodeString is `override def getNodeString: String = "assume " + term.toString + description.map(" (" + _ + ")").getOrElse("")`.
func (x *SimpleAssumptionNode) GetNodeString() string {
	suffix := ""
	if x.description.IsDefined() {
		suffix = " (" + x.description.Get() + ")"
	}
	return "assume " + rt.Str(x.term) + suffix
}

func (x *SimpleAssumptionNode) ProductPrefix() string { return "SimpleAssumptionNode" }
func (x *SimpleAssumptionNode) ProductElements() []any {
	return []any{x.id, x.term, x.description, x.metadata}
}

// AxiomAssumptionNode is the case class `AxiomAssumptionNode(id: Int, term: Term, description: Option[String], metadata: NodeMetadata)`.
type AxiomAssumptionNode struct {
	GeneralAssumptionNodeBase
	id          int
	term        Term
	description rt.Option[string]
	metadata    *NodeMetadata
}

// NewAxiomAssumptionNode is the constructor of AxiomAssumptionNode.
func NewAxiomAssumptionNode(id int, term Term, description rt.Option[string], metadata *NodeMetadata) *AxiomAssumptionNode {
	x := &AxiomAssumptionNode{id: id, term: term, description: description, metadata: metadata}
	x.InitSelf(x)
	return x
}

// Id is the param val `id`.
func (x *AxiomAssumptionNode) Id() int { return x.id }

// Term is the param val `term`.
func (x *AxiomAssumptionNode) Term() Term { return x.term }

// Description is the param val `description`.
func (x *AxiomAssumptionNode) Description() rt.Option[string] { return x.description }

// Metadata is the param val `metadata`.
func (x *AxiomAssumptionNode) Metadata() *NodeMetadata { return x.metadata }

// GetNodeString is `override def getNodeString: String = "assume axiom " + term.toString + description.map(" (" + _ + ")").getOrElse("")`.
func (x *AxiomAssumptionNode) GetNodeString() string {
	suffix := ""
	if x.description.IsDefined() {
		suffix = " (" + x.description.Get() + ")"
	}
	return "assume axiom " + rt.Str(x.term) + suffix
}

// GetNodeType is `override def getNodeType: String = "Axiom"`.
func (x *AxiomAssumptionNode) GetNodeType() string { return "Axiom" }

func (x *AxiomAssumptionNode) ProductPrefix() string { return "AxiomAssumptionNode" }
func (x *AxiomAssumptionNode) ProductElements() []any {
	return []any{x.id, x.term, x.description, x.metadata}
}

// SimpleAssertionNode is the case class `SimpleAssertionNode(id: Int, term: Term, metadata: NodeMetadata, hasFailed: Boolean = false)`.
type SimpleAssertionNode struct {
	GeneralAssertionNodeBase
	id        int
	term      Term
	metadata  *NodeMetadata
	hasFailed bool
}

// NewSimpleAssertionNode is the constructor of SimpleAssertionNode.
func NewSimpleAssertionNode(id int, term Term, metadata *NodeMetadata, hasFailed bool) *SimpleAssertionNode {
	x := &SimpleAssertionNode{id: id, term: term, metadata: metadata, hasFailed: hasFailed}
	x.InitSelf(x)
	return x
}

// Id is the param val `id`.
func (x *SimpleAssertionNode) Id() int { return x.id }

// Term is the param val `term`.
func (x *SimpleAssertionNode) Term() Term { return x.term }

// Metadata is the param val `metadata`.
func (x *SimpleAssertionNode) Metadata() *NodeMetadata { return x.metadata }

// HasFailed is the param val `hasFailed`.
func (x *SimpleAssertionNode) HasFailed() bool { return x.hasFailed }

// GetNodeString is `override def getNodeString: String = "assert " + term.toString`.
func (x *SimpleAssertionNode) GetNodeString() string { return "assert " + rt.Str(x.term) }

// GetAssertFailedNode is `override def getAssertFailedNode: GeneralAssertionNode = copy(hasFailed = true)`.
func (x *SimpleAssertionNode) GetAssertFailedNode() GeneralAssertionNode {
	return NewSimpleAssertionNode(x.id, x.term, x.metadata, true)
}

func (x *SimpleAssertionNode) ProductPrefix() string { return "SimpleAssertionNode" }
func (x *SimpleAssertionNode) ProductElements() []any {
	return []any{x.id, x.term, x.metadata, x.hasFailed}
}

// SimpleCheckNode is the case class `SimpleCheckNode(id: Int, term: Term, metadata: NodeMetadata, hasFailed: Boolean = false)`.
type SimpleCheckNode struct {
	GeneralAssertionNodeBase
	id        int
	term      Term
	metadata  *NodeMetadata
	hasFailed bool
}

// NewSimpleCheckNode is the constructor of SimpleCheckNode.
func NewSimpleCheckNode(id int, term Term, metadata *NodeMetadata, hasFailed bool) *SimpleCheckNode {
	x := &SimpleCheckNode{id: id, term: term, metadata: metadata, hasFailed: hasFailed}
	x.InitSelf(x)
	return x
}

// Id is the param val `id`.
func (x *SimpleCheckNode) Id() int { return x.id }

// Term is the param val `term`.
func (x *SimpleCheckNode) Term() Term { return x.term }

// Metadata is the param val `metadata`.
func (x *SimpleCheckNode) Metadata() *NodeMetadata { return x.metadata }

// HasFailed is the param val `hasFailed`.
func (x *SimpleCheckNode) HasFailed() bool { return x.hasFailed }

// GetNodeString is `override def getNodeString: String = "check " + term`.
func (x *SimpleCheckNode) GetNodeString() string { return "check " + rt.Str(x.term) }

// GetNodeType is `override def getNodeType: String = "Check"`.
func (x *SimpleCheckNode) GetNodeType() string { return "Check" }

// GetAssertFailedNode is `override def getAssertFailedNode: GeneralAssertionNode = copy(hasFailed = true)`.
func (x *SimpleCheckNode) GetAssertFailedNode() GeneralAssertionNode {
	return NewSimpleCheckNode(x.id, x.term, x.metadata, true)
}

func (x *SimpleCheckNode) ProductPrefix() string { return "SimpleCheckNode" }
func (x *SimpleCheckNode) ProductElements() []any {
	return []any{x.id, x.term, x.metadata, x.hasFailed}
}

// PermissionInhaleNode is the case class `PermissionInhaleNode(id: Int, chunk: Chunk, term: Term, metadata: NodeMetadata, labelNode: LabelNode)`
// extending GeneralAssumptionNode with ChunkAnalysisInfo.
type PermissionInhaleNode struct {
	GeneralAssumptionNodeBase
	id        int
	chunk     Chunk
	term      Term
	metadata  *NodeMetadata
	labelNode *LabelNode
}

// NewPermissionInhaleNode is the constructor of PermissionInhaleNode.
func NewPermissionInhaleNode(id int, chunk Chunk, term Term, metadata *NodeMetadata, labelNode *LabelNode) *PermissionInhaleNode {
	x := &PermissionInhaleNode{id: id, chunk: chunk, term: term, metadata: metadata, labelNode: labelNode}
	x.InitSelf(x)
	return x
}

// Id is the override param val `id`.
func (x *PermissionInhaleNode) Id() int { return x.id }

// Chunk is the override param val `chunk`.
func (x *PermissionInhaleNode) Chunk() Chunk { return x.chunk }

// Term is the override param val `term`.
func (x *PermissionInhaleNode) Term() Term { return x.term }

// Metadata is the override param val `metadata`.
func (x *PermissionInhaleNode) Metadata() *NodeMetadata { return x.metadata }

// LabelNode is the override param val `labelNode`.
func (x *PermissionInhaleNode) LabelNode() *LabelNode { return x.labelNode }

func (*PermissionInhaleNode) Is_ChunkAnalysisInfo() {}

// GetNodeString is `override def getNodeString: String = "inhale " + chunk.toString`.
func (x *PermissionInhaleNode) GetNodeString() string { return "inhale " + rt.Str(x.chunk) }

// GetNodeType is `override def getNodeType: String = "Inhale"`.
func (x *PermissionInhaleNode) GetNodeType() string { return "Inhale" }

func (x *PermissionInhaleNode) ProductPrefix() string { return "PermissionInhaleNode" }
func (x *PermissionInhaleNode) ProductElements() []any {
	return []any{x.id, x.chunk, x.term, x.metadata, x.labelNode}
}

// PermissionExhaleNode is the case class `PermissionExhaleNode(id: Int, chunk: Chunk, term: Term, metadata: NodeMetadata, labelNode: LabelNode,
// hasFailed: Boolean = false)` extending GeneralAssertionNode with ChunkAnalysisInfo.
type PermissionExhaleNode struct {
	GeneralAssertionNodeBase
	id        int
	chunk     Chunk
	term      Term
	metadata  *NodeMetadata
	labelNode *LabelNode
	hasFailed bool
}

// NewPermissionExhaleNode is the constructor of PermissionExhaleNode.
func NewPermissionExhaleNode(id int, chunk Chunk, term Term, metadata *NodeMetadata, labelNode *LabelNode, hasFailed bool) *PermissionExhaleNode {
	x := &PermissionExhaleNode{id: id, chunk: chunk, term: term, metadata: metadata, labelNode: labelNode, hasFailed: hasFailed}
	x.InitSelf(x)
	return x
}

// Id is the override param val `id`.
func (x *PermissionExhaleNode) Id() int { return x.id }

// Chunk is the override param val `chunk`.
func (x *PermissionExhaleNode) Chunk() Chunk { return x.chunk }

// Term is the override param val `term`.
func (x *PermissionExhaleNode) Term() Term { return x.term }

// Metadata is the override param val `metadata`.
func (x *PermissionExhaleNode) Metadata() *NodeMetadata { return x.metadata }

// LabelNode is the override param val `labelNode`.
func (x *PermissionExhaleNode) LabelNode() *LabelNode { return x.labelNode }

// HasFailed is the override param val `hasFailed`.
func (x *PermissionExhaleNode) HasFailed() bool { return x.hasFailed }

func (*PermissionExhaleNode) Is_ChunkAnalysisInfo() {}

// GetNodeType is `override def getNodeType: String = "Exhale"`.
func (x *PermissionExhaleNode) GetNodeType() string { return "Exhale" }

// GetNodeString is `override def getNodeString: String = "exhale " + chunk.toString`.
func (x *PermissionExhaleNode) GetNodeString() string { return "exhale " + rt.Str(x.chunk) }

// GetAssertFailedNode is `override def getAssertFailedNode: GeneralAssertionNode = copy(hasFailed = true)`.
func (x *PermissionExhaleNode) GetAssertFailedNode() GeneralAssertionNode {
	return NewPermissionExhaleNode(x.id, x.chunk, x.term, x.metadata, x.labelNode, true)
}

func (x *PermissionExhaleNode) ProductPrefix() string { return "PermissionExhaleNode" }
func (x *PermissionExhaleNode) ProductElements() []any {
	return []any{x.id, x.chunk, x.term, x.metadata, x.labelNode, x.hasFailed}
}

// LabelNode is the case class `LabelNode(id: Int, term: Var, labelMemberStr: String)` extending GeneralAssumptionNode.
// Label nodes are nodes used internally, mostly used to improve precision of the dependency analysis.
// By default, they get removed from the final graph. When debugging the DA is enabled, they are kept but still marked internal.
type LabelNode struct {
	GeneralAssumptionNodeBase
	id             int
	term           *Var
	labelMemberStr string
	metadata       *NodeMetadata
	description    string
}

// NewLabelNode is the constructor of LabelNode. The class body vals metadata and description are computed here.
func NewLabelNode(id int, term *Var, labelMemberStr string) *LabelNode {
	x := &LabelNode{id: id, term: term, labelMemberStr: labelMemberStr}
	x.InitSelf(x)
	x.metadata = NewNodeMetadata(silver.NewNoDependencyAnalysisSourceInfo(), silver.InternalObj, silver.NewNoDependencyAnalysisMerge(), nil, labelMemberStr)
	x.description = rt.Str(term)
	return x
}

// Id is the override param val `id`.
func (x *LabelNode) Id() int { return x.id }

// Term is the override param val `term`.
func (x *LabelNode) Term() Term { return x.term }

// LabelMemberStr is the param val `labelMemberStr`.
func (x *LabelNode) LabelMemberStr() string { return x.labelMemberStr }

// Metadata is the override val `metadata`.
func (x *LabelNode) Metadata() *NodeMetadata { return x.metadata }

// Description is the val `description`.
func (x *LabelNode) Description() string { return x.description }

// GetNodeType is `override def getNodeType: String = "Label"`.
func (x *LabelNode) GetNodeType() string { return "Label" }

// GetNodeString is `override def getNodeString: String = "assume " + description`.
func (x *LabelNode) GetNodeString() string { return "assume " + x.description }

func (x *LabelNode) ProductPrefix() string { return "LabelNode" }
func (x *LabelNode) ProductElements() []any {
	return []any{x.id, x.term, x.labelMemberStr}
}

// InfeasibilityNode is the case class `InfeasibilityNode(id: Int, infeasibleSourceInfo: DependencyAnalysisSourceInfo, infeasibleOriginType: OriginType,
// infeasibleMemberStr: String)` extending GeneralAssumptionNode.
//
// Represents the fact that a branch has been found to be infeasible allowing us to distinguish between dependencies
// coming from the fact that the assertion is not reachable on a given path and dependencies used to prove the
// assertion on feasible paths.
//
// Infeasibility nodes should always depend on the proof of false.
// All subsequent assertions on the infeasible path should depend on the infeasibility node.
type InfeasibilityNode struct {
	GeneralAssumptionNodeBase
	id                   int
	infeasibleSourceInfo silver.DependencyAnalysisSourceInfo
	infeasibleOriginType silver.OriginType
	infeasibleMemberStr  string
	term                 Term
	metadata             *NodeMetadata
	description          string
}

// NewInfeasibilityNode is the constructor of InfeasibilityNode. The class body vals term, metadata and description are computed here.
func NewInfeasibilityNode(id int, infeasibleSourceInfo silver.DependencyAnalysisSourceInfo, infeasibleOriginType silver.OriginType, infeasibleMemberStr string) *InfeasibilityNode {
	x := &InfeasibilityNode{id: id, infeasibleSourceInfo: infeasibleSourceInfo, infeasibleOriginType: infeasibleOriginType, infeasibleMemberStr: infeasibleMemberStr}
	x.InitSelf(x)
	x.term = FalseObj
	x.metadata = NewNodeMetadata(infeasibleSourceInfo, infeasibleOriginType, silver.NewNoDependencyAnalysisMerge(), nil, infeasibleMemberStr)
	x.description = "False"
	return x
}

// Id is the override param val `id`.
func (x *InfeasibilityNode) Id() int { return x.id }

// InfeasibleSourceInfo is the param val `infeasibleSourceInfo`.
func (x *InfeasibilityNode) InfeasibleSourceInfo() silver.DependencyAnalysisSourceInfo {
	return x.infeasibleSourceInfo
}

// InfeasibleOriginType is the param val `infeasibleOriginType`.
func (x *InfeasibilityNode) InfeasibleOriginType() silver.OriginType { return x.infeasibleOriginType }

// InfeasibleMemberStr is the param val `infeasibleMemberStr`.
func (x *InfeasibilityNode) InfeasibleMemberStr() string { return x.infeasibleMemberStr }

// Term is the override val `term`.
func (x *InfeasibilityNode) Term() Term { return x.term }

// Metadata is the override val `metadata`.
func (x *InfeasibilityNode) Metadata() *NodeMetadata { return x.metadata }

// Description is the val `description`.
func (x *InfeasibilityNode) Description() string { return x.description }

// GetNodeType is `override def getNodeType: String = "Infeasible"`.
func (x *InfeasibilityNode) GetNodeType() string { return "Infeasible" }

// GetNodeString is `override def getNodeString: String = "infeasible"`.
func (x *InfeasibilityNode) GetNodeString() string { return "infeasible" }

func (x *InfeasibilityNode) ProductPrefix() string { return "InfeasibilityNode" }
func (x *InfeasibilityNode) ProductElements() []any {
	return []any{x.id, x.infeasibleSourceInfo, x.infeasibleOriginType, x.infeasibleMemberStr}
}

// DependencyNodeFactoryT holds the members of the Scala object DependencyNodeFactory.
type DependencyNodeFactoryT struct{ _ byte }

var DependencyNodeFactory = &DependencyNodeFactoryT{}

// CreateSimpleAssumptionNode is `def createSimpleAssumptionNode(term: Term, description: Option[String], metadata: NodeMetadata): SimpleAssumptionNode`.
func (f *DependencyNodeFactoryT) CreateSimpleAssumptionNode(term Term, description rt.Option[string], metadata *NodeMetadata) *SimpleAssumptionNode {
	return NewSimpleAssumptionNode(DependencyGraphHelper.NextId(), term, description, metadata)
}

// CreateAxiomAssumptionNode is `def createAxiomAssumptionNode(term: Term, description: Option[String], metadata: NodeMetadata): AxiomAssumptionNode`.
func (f *DependencyNodeFactoryT) CreateAxiomAssumptionNode(term Term, description rt.Option[string], metadata *NodeMetadata) *AxiomAssumptionNode {
	return NewAxiomAssumptionNode(DependencyGraphHelper.NextId(), term, description, metadata)
}

// CreateSimpleAssertionNode is `def createSimpleAssertionNode(term: Term, metadata: NodeMetadata, hasFailed: Boolean = false): SimpleAssertionNode`.
// Scala default arguments are passed explicitly by callers.
func (f *DependencyNodeFactoryT) CreateSimpleAssertionNode(term Term, metadata *NodeMetadata, hasFailed bool) *SimpleAssertionNode {
	return NewSimpleAssertionNode(DependencyGraphHelper.NextId(), term, metadata, hasFailed)
}

// CreateSimpleCheckNode is `def createSimpleCheckNode(term: Term, metadata: NodeMetadata, hasFailed: Boolean = false): SimpleCheckNode`.
// Scala default arguments are passed explicitly by callers.
func (f *DependencyNodeFactoryT) CreateSimpleCheckNode(term Term, metadata *NodeMetadata, hasFailed bool) *SimpleCheckNode {
	return NewSimpleCheckNode(DependencyGraphHelper.NextId(), term, metadata, hasFailed)
}

// CreatePermissionInhaleNode is `def createPermissionInhaleNode(chunk: Chunk, term: Term, metadata: NodeMetadata, labelNode: LabelNode): PermissionInhaleNode`.
func (f *DependencyNodeFactoryT) CreatePermissionInhaleNode(chunk Chunk, term Term, metadata *NodeMetadata, labelNode *LabelNode) *PermissionInhaleNode {
	return NewPermissionInhaleNode(DependencyGraphHelper.NextId(), chunk, term, metadata, labelNode)
}

// CreatePermissionExhaleNode is `def createPermissionExhaleNode(chunk: Chunk, term: Term, metadata: NodeMetadata, labelNode: LabelNode,
// hasFailed: Boolean = false): PermissionExhaleNode`.
// Scala default arguments are passed explicitly by callers.
func (f *DependencyNodeFactoryT) CreatePermissionExhaleNode(chunk Chunk, term Term, metadata *NodeMetadata, labelNode *LabelNode, hasFailed bool) *PermissionExhaleNode {
	return NewPermissionExhaleNode(DependencyGraphHelper.NextId(), chunk, term, metadata, labelNode, hasFailed)
}

// CreateLabelNode is `def createLabelNode(term: Var, memberStr: String): LabelNode`.
func (f *DependencyNodeFactoryT) CreateLabelNode(term *Var, memberStr string) *LabelNode {
	return NewLabelNode(DependencyGraphHelper.NextId(), term, memberStr)
}

// CreateInfeasibilityNode is `def createInfeasibilityNode(sourceInfo: DependencyAnalysisSourceInfo, originType: OriginType, memberStr: String): InfeasibilityNode`.
func (f *DependencyNodeFactoryT) CreateInfeasibilityNode(sourceInfo silver.DependencyAnalysisSourceInfo, originType silver.OriginType, memberStr string) *InfeasibilityNode {
	return NewInfeasibilityNode(DependencyGraphHelper.NextId(), sourceInfo, originType, memberStr)
}
