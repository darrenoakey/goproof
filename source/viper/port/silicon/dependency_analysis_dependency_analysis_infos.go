// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/DependencyAnalysisInfos.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/*
  Why taking the first SOURCE INFO and DEPENDENCY TYPE that was encountered?
    First, nodes created while evaluating a subexpression are considered to be part of its parent expression/statement.
      This follows our definition saying that if a statement is executed, it is fully executed, thus requiring all proof obligations of all subexpressions
      and introducing all assumptions of all subexpressions. Similarly, an expression is always fully evaluated.
    Second, some statements/expressions introduce proof obligations and assumptions taken from another source.
      For example, method calls require the proof of all preconditions, which are taken from the method declaration. The source info of these preconditions
      is different from the method call, but we still want the resulting proof obligations to be represented as part of the method call's node.
      In this case, we have to consider the first source info (the method call) for the dependency nodes. For debugging purposes, it is valuable
      to keep track of the precondition's sources anyway, although they are irrelevant for the dependency nodes. Similarly, the dependency type of
      preconditions is different from the dependency type of method calls. We should consider the one from the method calls.
    Also note that Silicon already handles composed statements (if, while, seqn) and invokes exec only on single statements, which is why we do
      not need to handle these cases. Similarly, expressions are split into their top-level conjuncts whenever appropriate.

    What are MERGE INFOS and how do I use them?
      The merge infos are one of the main measures to make the analysis more precise. It indicates which edges, that are not already discovered through
      UNSAT cores, are added to intra-procedural graphs. All nodes with the same merge info are interconnected, i.e. all its assumption nodes depend on (have an edge to)
      all its assertion nodes. By default, the merge info is identical to the source info. However, we can control this behavior
      by setting custom merge infos. Nodes can have arbitrarily many merge infos, e.g. some nodes have merge info A, some have B,
      and some have both thus connecting A and B in a controlled manner. An example usage can be found for field assignments (DefaultHeapSupportRules.execFieldAssign).

    What are JOIN INFOS and how do I use them?
      Join infos specify how intra-procedural graphs are joined to obtain the final (interprocedural) dependency graph.
      They are mainly attached to method and function calls, and pre/postconditions, but they might be defined by frontends already
      and thus be propagated as part of the Viper AST node's info field.
 */

// AnalysisInfos is the abstract class `AnalysisInfos`.
//
// Information about the currently evaluated/executed Viper AST node that is passed down through the symbolic execution rules.
// An analysis provides its own instantiation. If no analysis is enabled, [[NoopAnalysisInfos]] is used.
type AnalysisInfos interface {
	Is_AnalysisInfos()

	AnalysisEnabled() bool

	AddInfo(info silver.Info, node silver.Node) AnalysisInfos
	AddInfo2(info silver.Info) AnalysisInfos
	AddInfo3(infoString string, pos silver.Position, dependencyType *silver.DependencyType) AnalysisInfos

	OverrideDependencyType(dependencyType *silver.DependencyType) AnalysisInfos
	OverrideDependencyType2(assumptionType silver.OriginType) AnalysisInfos
	OverrideSourceInfo(source silver.DependencyAnalysisSourceInfo) AnalysisInfos

	// MissingInfos returns descriptions of the information that is missing from these infos and was replaced by placeholders.
	MissingInfos() []string

	GetSourceInfo() silver.DependencyAnalysisSourceInfo
	GetDependencyType() *silver.DependencyType
	GetMergeInfo() silver.DependencyAnalysisMergeInfo
	GetJoinInfo() []*silver.SimpleDependencyAnalysisJoin

	WithMergeInfo(mergeInfo silver.DependencyAnalysisMergeInfo) AnalysisInfos
	WithJoinInfo(joinInfo silver.DependencyAnalysisJoinInfo) AnalysisInfos
	RemoveSinkJoinInfos() AnalysisInfos
	WithInfo(sourceInfo silver.DependencyAnalysisSourceInfo, dependencyType *silver.DependencyType) AnalysisInfos
	WithInfo2(sourceInfo silver.DependencyAnalysisSourceInfo, assumptionType silver.OriginType) AnalysisInfos

	// WithoutSourceInfos forgets all source infos encountered so far.
	WithoutSourceInfos() AnalysisInfos
	// WithAssertionType replaces all dependency types by the current one, with its assertion type set to `assertionType`.
	WithAssertionType(assertionType silver.OriginType) AnalysisInfos

	// ForChunk gives infos for creating a chunk that represents permission added to the heap.
	ForChunk() *AnalysisInfosForChunks
	// ForExhaledChunk gives infos for creating a chunk that represents permission removed from the heap, see [[AnalysisInfosForChunks]].
	ForExhaledChunk() *AnalysisInfosForChunks
}

// AnalysisInfos_ForChunk is the concrete member `def forChunk = AnalysisInfosForChunks(this, isExhaledChunk = false)`
// of the trait AnalysisInfos.
func AnalysisInfos_ForChunk(self AnalysisInfos) *AnalysisInfosForChunks {
	return NewAnalysisInfosForChunks(self, false)
}

// AnalysisInfos_ForExhaledChunk is the concrete member `def forExhaledChunk = AnalysisInfosForChunks(this, isExhaledChunk = true)`
// of the trait AnalysisInfos.
func AnalysisInfos_ForExhaledChunk(self AnalysisInfos) *AnalysisInfosForChunks {
	return NewAnalysisInfosForChunks(self, true)
}

// AnalysisInfosObjT is the object AnalysisInfos.
type AnalysisInfosObjT struct{ _ byte }

var AnalysisInfosObj = &AnalysisInfosObjT{}

// Default is `def default(analysisEnabled: Boolean): AnalysisInfos`.
//
// Empty infos for the dependency analysis if `analysisEnabled` holds, [[NoopAnalysisInfos]] otherwise.
// During symbolic execution, use Decider#defaultAnalysisInfos instead.
func (*AnalysisInfosObjT) Default(analysisEnabled bool) AnalysisInfos {
	if analysisEnabled {
		return NewDependencyAnalysisInfos(nil, nil, nil, nil, nil)
	}
	return NoopAnalysisInfos
}

// AnalysisInfosForChunks is the case class `AnalysisInfosForChunks(analysisInfos: AnalysisInfos, isExhaledChunk: Boolean)`.
//
// Analysis infos passed to the [[viper.silicon.state.chunks.ChunkFactory]].
//
// @param isExhaledChunk set if the created chunk does not represent permission that is added to the heap, but permission
//
//	that is removed from it (e.g. the permission taken from a chunk while exhaling). Such a chunk is
//	typically discarded after its creation; the dependency analysis records it as a proof obligation
//	(permission exhale node) instead of as an assumption (permission inhale node).
type AnalysisInfosForChunks struct {
	analysisInfos  AnalysisInfos
	isExhaledChunk bool
}

// NewAnalysisInfosForChunks is the constructor of AnalysisInfosForChunks.
func NewAnalysisInfosForChunks(analysisInfos AnalysisInfos, isExhaledChunk bool) *AnalysisInfosForChunks {
	return &AnalysisInfosForChunks{analysisInfos: analysisInfos, isExhaledChunk: isExhaledChunk}
}

// AnalysisInfos is the param val `analysisInfos`.
func (x *AnalysisInfosForChunks) AnalysisInfos() AnalysisInfos { return x.analysisInfos }

// IsExhaledChunk is the param val `isExhaledChunk`.
func (x *AnalysisInfosForChunks) IsExhaledChunk() bool { return x.isExhaledChunk }

func (*AnalysisInfosForChunks) ProductPrefix() string { return "AnalysisInfosForChunks" }
func (x *AnalysisInfosForChunks) ProductElements() []any {
	return []any{x.analysisInfos, x.isExhaledChunk}
}

// NoopAnalysisInfosT is the case object NoopAnalysisInfos, which extends AnalysisInfos.
//
// Analysis infos used while no analysis is enabled: they do not record anything and all getters return placeholders.
type NoopAnalysisInfosT struct{ _ byte;sourceNoop *sourceNoopAnalysisOwner }

var NoopAnalysisInfos = newNoopAnalysisInfosT()

func newNoopAnalysisInfosT() *NoopAnalysisInfosT {
	return &NoopAnalysisInfosT{}
}

func (*NoopAnalysisInfosT) Is_AnalysisInfos() {}

// AnalysisEnabled is `val analysisEnabled: Boolean = false`.
func (x *NoopAnalysisInfosT) AnalysisEnabled() bool { x.requireValidSourceNoop(); return false }

func (x *NoopAnalysisInfosT) AddInfo(info silver.Info, node silver.Node) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) AddInfo2(info silver.Info) AnalysisInfos { x.requireValidSourceNoop(); return NoopAnalysisInfos }
func (x *NoopAnalysisInfosT) AddInfo3(infoString string, pos silver.Position, dependencyType *silver.DependencyType) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) OverrideDependencyType(dependencyType *silver.DependencyType) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) OverrideDependencyType2(assumptionType silver.OriginType) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) OverrideSourceInfo(source silver.DependencyAnalysisSourceInfo) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) MissingInfos() []string { x.requireOrdinaryNoopProjection(); return nil }
func (x *NoopAnalysisInfosT) GetSourceInfo() silver.DependencyAnalysisSourceInfo { x.requireOrdinaryNoopProjection();
	return silver.NewStringDependencyAnalysisSourceInfo("Unknown", silver.NoPosition)
}
func (x *NoopAnalysisInfosT) GetDependencyType() *silver.DependencyType { x.requireOrdinaryNoopProjection();
	return silver.Unknown.AsDepType()
}
func (x *NoopAnalysisInfosT) GetMergeInfo() silver.DependencyAnalysisMergeInfo { x.requireOrdinaryNoopProjection();
	return silver.NewNoDependencyAnalysisMerge()
}
func (x *NoopAnalysisInfosT) GetJoinInfo() []*silver.SimpleDependencyAnalysisJoin { x.requireOrdinaryNoopProjection(); return nil }
func (x *NoopAnalysisInfosT) WithMergeInfo(mergeInfo silver.DependencyAnalysisMergeInfo) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) WithJoinInfo(joinInfo silver.DependencyAnalysisJoinInfo) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) RemoveSinkJoinInfos() AnalysisInfos { x.requireValidSourceNoop(); return NoopAnalysisInfos }
func (x *NoopAnalysisInfosT) WithInfo(sourceInfo silver.DependencyAnalysisSourceInfo, dependencyType *silver.DependencyType) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) WithInfo2(sourceInfo silver.DependencyAnalysisSourceInfo, assumptionType silver.OriginType) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}
func (x *NoopAnalysisInfosT) WithoutSourceInfos() AnalysisInfos { x.requireValidSourceNoop(); return NoopAnalysisInfos }
func (x *NoopAnalysisInfosT) WithAssertionType(assertionType silver.OriginType) AnalysisInfos { x.requireValidSourceNoop();
	return NoopAnalysisInfos
}

func (x *NoopAnalysisInfosT) ForChunk() *AnalysisInfosForChunks { x.requireOrdinaryNoopProjection();
	return AnalysisInfos_ForChunk(NoopAnalysisInfos)
}
func (x *NoopAnalysisInfosT) ForExhaledChunk() *AnalysisInfosForChunks { x.requireOrdinaryNoopProjection();
	return AnalysisInfos_ForExhaledChunk(NoopAnalysisInfos)
}
func (*NoopAnalysisInfosT) ProductPrefix() string { return "NoopAnalysisInfos" }
func (x *NoopAnalysisInfosT) ProductElements() []any { x.requireOrdinaryNoopProjection();
	return nil
}

// DependencyAnalysisInfos is the case class
//
//	DependencyAnalysisInfos(sourceInfos: List[DependencyAnalysisSourceInfo], dependencyTypes: List[DependencyTypeInfo],
//	    mergeInfos: List[DependencyAnalysisMergeInfo], joinInfos: List[DependencyAnalysisJoinInfo], nodes: List[ast.Node])
//
// Stores all information about the currently evaluated/executed Viper AST node. This info is used to derive the parameters for the low-level dependency nodes.
// Only used while the dependency analysis is enabled, see [[AnalysisInfos.default]].
//
// @param sourceInfos list of sourceInfos encountered during execution/evaluation of the current Viper AST node.
//
//	The head of the list corresponds to the first source info that was encountered (unless it got overridden at some point).
//	This head is used as the sourceInfo when creating dependency nodes, indicating the user-level dependency node they belong to.
//	The tail of sourceInfos is mainly used for debugging purposes or might be used for more fine-grained tracking in the future.
//	The source info should always be set when creating nodes. Otherwise, the analysis might be unsound.
//
// @param dependencyTypes list of dependencyTypes encountered during execution/evaluation of the current Viper AST node.
//
//	Similarly to sourceInfos, the head is the first dependency type encountered (unless overridden) and determines the
//	dependency type when creating dependency nodes. We keep the tail for debugging purposes.
//	The dependency type should always be set when creating nodes. Otherwise, the analysis might be unsound.
//
// @param mergeInfos list of mergeInfos encountered during execution/evaluation of the current Viper AST node.
//
//	They indicate which edges need to be added to the low-level, intraprocedural graph.
//	The head determines the merge info of newly created dependency nodes, and the tail is ignored.
//	If mergeInfos is empty, the source info determines the dependency node's merge info (see getSourceInfo).
//
// @param joinInfos list of joinInfos encountered during execution/evaluation of the current Viper AST node.
//
//	They indicate how to join graphs of different procedures.
//	All join infos are relevant and thus propagated to newly created dependency nodes.
//	If join infos is empty, dependency nodes are created without join infos, thus they are irrelevant for joining graphs.
//
// @param nodes  list of Viper AST nodes indicating the evaluation stack. The head of this list corresponds to the current Viper AST node being evaluated/executed.
//
//	The tail indicates its subexpressions in the order they got evaluated.
type DependencyAnalysisInfos struct {
	sourceInfos     []silver.DependencyAnalysisSourceInfo
	dependencyTypes []*silver.DependencyTypeInfo
	mergeInfos      []silver.DependencyAnalysisMergeInfo
	joinInfos       []silver.DependencyAnalysisJoinInfo
	nodes           []silver.Node
}

// NewDependencyAnalysisInfos is the constructor of DependencyAnalysisInfos.
func NewDependencyAnalysisInfos(sourceInfos []silver.DependencyAnalysisSourceInfo, dependencyTypes []*silver.DependencyTypeInfo,
	mergeInfos []silver.DependencyAnalysisMergeInfo, joinInfos []silver.DependencyAnalysisJoinInfo,
	nodes []silver.Node) *DependencyAnalysisInfos {
	return &DependencyAnalysisInfos{
		sourceInfos:     sourceInfos,
		dependencyTypes: dependencyTypes,
		mergeInfos:      mergeInfos,
		joinInfos:       joinInfos,
		nodes:           nodes,
	}
}

func (*DependencyAnalysisInfos) Is_AnalysisInfos() {}

// SourceInfos is the param val `sourceInfos`.
func (x *DependencyAnalysisInfos) SourceInfos() []silver.DependencyAnalysisSourceInfo {
	return x.sourceInfos
}

// DependencyTypes is the param val `dependencyTypes`.
func (x *DependencyAnalysisInfos) DependencyTypes() []*silver.DependencyTypeInfo {
	return x.dependencyTypes
}

// MergeInfos is the param val `mergeInfos`.
func (x *DependencyAnalysisInfos) MergeInfos() []silver.DependencyAnalysisMergeInfo {
	return x.mergeInfos
}

// JoinInfos is the param val `joinInfos`.
func (x *DependencyAnalysisInfos) JoinInfos() []silver.DependencyAnalysisJoinInfo {
	return x.joinInfos
}

// Nodes is the param val `nodes`.
func (x *DependencyAnalysisInfos) Nodes() []silver.Node { return x.nodes }

// AnalysisEnabled is `val analysisEnabled: Boolean = true`.
func (*DependencyAnalysisInfos) AnalysisEnabled() bool { return true }

// AddInfo is `def addInfo(info: ast.Info, node: ast.Node): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) AddInfo(info silver.Info, node silver.Node) AnalysisInfos {
	a := x.AddInfo2(info).(*DependencyAnalysisInfos)
	return a.copyFields(a.sourceInfos, a.dependencyTypes, a.mergeInfos, a.joinInfos, rt.Append(x.nodes, node))
}

// AddInfo2 is `def addInfo(info: ast.Info): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) AddInfo2(info silver.Info) AnalysisInfos {
	newSourceInfos := rt.Concat(x.sourceInfos, silver.Info_GetUniqueInfo[silver.DependencyAnalysisSourceInfo](info).ToSeq())
	newDependencyInfos := rt.Concat(x.dependencyTypes, silver.Info_GetUniqueInfo[*silver.DependencyTypeInfo](info).ToSeq())
	newMergeInfos := rt.Concat(x.mergeInfos, silver.Info_GetUniqueInfo[silver.DependencyAnalysisMergeInfo](info).ToSeq())
	newJoinInfos := rt.Concat(x.joinInfos, silver.Info_GetUniqueInfo[silver.DependencyAnalysisJoinInfo](info).ToSeq())
	return x.copyFields(newSourceInfos, newDependencyInfos, newMergeInfos, newJoinInfos, x.nodes)
}

// AddInfo3 is `def addInfo(infoString: String, pos: ast.Position, dependencyType: DependencyType): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) AddInfo3(infoString string, pos silver.Position, dependencyType *silver.DependencyType) AnalysisInfos {
	return x.copyFields(
		rt.Concat(x.sourceInfos, []silver.DependencyAnalysisSourceInfo{silver.NewStringDependencyAnalysisSourceInfo(infoString, pos)}),
		rt.Concat(x.dependencyTypes, []*silver.DependencyTypeInfo{silver.NewDependencyTypeInfo(dependencyType)}),
		x.mergeInfos, x.joinInfos, x.nodes)
}

// OverrideDependencyType is `def overrideDependencyType(dependencyType: DependencyType): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) OverrideDependencyType(dependencyType *silver.DependencyType) AnalysisInfos {
	return x.copyFields(x.sourceInfos,
		rt.Prepend(silver.NewDependencyTypeInfo(dependencyType), x.dependencyTypes),
		x.mergeInfos, x.joinInfos, x.nodes)
}

// OverrideDependencyType2 is `def overrideDependencyType(assumptionType: OriginType): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) OverrideDependencyType2(assumptionType silver.OriginType) AnalysisInfos {
	return x.copyFields(x.sourceInfos,
		rt.Prepend(silver.NewDependencyTypeInfo(silver.NewDependencyType1(assumptionType)), x.dependencyTypes),
		x.mergeInfos, x.joinInfos, x.nodes)
}

// OverrideSourceInfo is `def overrideSourceInfo(source: DependencyAnalysisSourceInfo): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) OverrideSourceInfo(source silver.DependencyAnalysisSourceInfo) AnalysisInfos {
	return x.copyFields(rt.Prepend(source, x.sourceInfos), x.dependencyTypes, x.mergeInfos, x.joinInfos, x.nodes)
}

// getNodeInfo is `private def getNodeInfo(n: ast.Node): String`.
func (x *DependencyAnalysisInfos) getNodeInfo(n silver.Node) string {
	if p, ok := n.(silver.Positioned); ok {
		return fmt.Sprintf("%s (%s)", rt.Str(n), rt.Str(p.Pos()))
	}
	return fmt.Sprintf("%s (???)", rt.Str(n))
}

// getDebugInfo is `private def getDebugInfo: String`.
func (x *DependencyAnalysisInfos) getDebugInfo() string {
	sourceInfo := ""
	if len(x.sourceInfos) > 0 {
		sourceInfo = "source info: " + rt.Str(x.sourceInfos[0]) + " "
	}
	nodeInfo := "no AST node recorded"
	if len(x.nodes) > 0 {
		nodeInfo = "nodes: " + strings.Join(rt.Map1(x.nodes, x.getNodeInfo), ", ")
	}
	return sourceInfo + nodeInfo
}

// MissingInfos is `def missingInfos: List[String]`.
func (x *DependencyAnalysisInfos) MissingInfos() []string {
	var missingSourceInfo []string
	if len(x.sourceInfos) == 0 {
		missingSourceInfo = []string{"Missing source info for " + x.getDebugInfo()}
	}
	var missingDependencyType []string
	if len(x.dependencyTypes) == 0 {
		missingDependencyType = []string{"Missing dependency type for " + x.getDebugInfo()}
	}
	var missingJoinSource []string
	if len(x.sourceInfos) == 0 && rt.Exists(x.joinInfos, func(j silver.DependencyAnalysisJoinInfo) bool {
		_, ok := j.(*silver.EvalStackDependencyAnalysisJoin)
		return ok
	}) {
		missingJoinSource = []string{"Missing source info for the join infos of " + x.getDebugInfo()}
	}
	return rt.Concat(missingSourceInfo, missingDependencyType, missingJoinSource)
}

// GetSourceInfo is `def getSourceInfo: DependencyAnalysisSourceInfo`.
func (x *DependencyAnalysisInfos) GetSourceInfo() silver.DependencyAnalysisSourceInfo {
	if len(x.sourceInfos) > 0 {
		return x.sourceInfos[0]
	}
	if len(x.nodes) > 0 {
		return silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(x.nodes[0])
	}
	return silver.NewStringDependencyAnalysisSourceInfo("Unknown", silver.NoPosition)
}

// GetDependencyType is `def getDependencyType: DependencyType`.
func (x *DependencyAnalysisInfos) GetDependencyType() *silver.DependencyType {
	if len(x.dependencyTypes) > 0 {
		return x.dependencyTypes[0].DependencyType()
	}
	return silver.Unknown.AsDepType()
}

// GetMergeInfo is `def getMergeInfo: DependencyAnalysisMergeInfo`.
func (x *DependencyAnalysisInfos) GetMergeInfo() silver.DependencyAnalysisMergeInfo {
	if len(x.mergeInfos) > 0 {
		return x.mergeInfos[0]
	}
	return silver.NewSimpleDependencyAnalysisMerge(x.GetSourceInfo())
}

// GetJoinInfo is `def getJoinInfo: List[SimpleDependencyAnalysisJoin]`.
func (x *DependencyAnalysisInfos) GetJoinInfo() []*silver.SimpleDependencyAnalysisJoin {
	return rt.Map1(x.joinInfos, func(j silver.DependencyAnalysisJoinInfo) *silver.SimpleDependencyAnalysisJoin {
		switch j := j.(type) {
		case *silver.EvalStackDependencyAnalysisJoin:
			var sourceInfo silver.DependencyAnalysisSourceInfo
			if len(x.sourceInfos) > 0 {
				sourceInfo = x.sourceInfos[len(x.sourceInfos)-1]
			} else if len(x.nodes) > 0 {
				sourceInfo = silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(x.nodes[len(x.nodes)-1])
			} else {
				sourceInfo = silver.NewStringDependencyAnalysisSourceInfo("Unknown", silver.NoPosition)
			}
			return silver.NewSimpleDependencyAnalysisJoin(sourceInfo, j.JoinType(), j.EdgeType(), false)
		case *silver.SimpleDependencyAnalysisJoin:
			return j
		default:
			panic(rt.NewMatchError(j))
		}
	})
}

// WithMergeInfo is `def withMergeInfo(mergeInfo: DependencyAnalysisMergeInfo): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) WithMergeInfo(mergeInfo silver.DependencyAnalysisMergeInfo) AnalysisInfos {
	return x.copyFields(x.sourceInfos, x.dependencyTypes,
		rt.Prepend(mergeInfo, x.mergeInfos), x.joinInfos, x.nodes)
}

// WithJoinInfo is `def withJoinInfo(joinInfo: DependencyAnalysisJoinInfo): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) WithJoinInfo(joinInfo silver.DependencyAnalysisJoinInfo) AnalysisInfos {
	return x.copyFields(x.sourceInfos, x.dependencyTypes, x.mergeInfos,
		rt.Prepend(joinInfo, x.joinInfos), x.nodes)
}

// RemoveSinkJoinInfos is `def removeSinkJoinInfos(): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) RemoveSinkJoinInfos() AnalysisInfos {
	return x.copyFields(x.sourceInfos, x.dependencyTypes, x.mergeInfos,
		rt.FilterNot(x.joinInfos, func(ji silver.DependencyAnalysisJoinInfo) bool {
			return rt.Equal(ji.JoinType(), silver.JoinType.Sink())
		}), x.nodes)
}

// WithInfo is `def withInfo(sourceInfo: DependencyAnalysisSourceInfo, dependencyType: DependencyType): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) WithInfo(sourceInfo silver.DependencyAnalysisSourceInfo, dependencyType *silver.DependencyType) AnalysisInfos {
	return x.OverrideSourceInfo(sourceInfo).(*DependencyAnalysisInfos).OverrideDependencyType(dependencyType).(*DependencyAnalysisInfos)
}

// WithInfo2 is `def withInfo(sourceInfo: DependencyAnalysisSourceInfo, assumptionType: OriginType): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) WithInfo2(sourceInfo silver.DependencyAnalysisSourceInfo, assumptionType silver.OriginType) AnalysisInfos {
	return x.OverrideSourceInfo(sourceInfo).(*DependencyAnalysisInfos).OverrideDependencyType2(assumptionType).(*DependencyAnalysisInfos)
}

// WithoutSourceInfos is `def withoutSourceInfos(): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) WithoutSourceInfos() AnalysisInfos {
	return x.copyFields(nil, x.dependencyTypes, x.mergeInfos, x.joinInfos, x.nodes)
}

// WithAssertionType is `def withAssertionType(assertionType: OriginType): DependencyAnalysisInfos`.
func (x *DependencyAnalysisInfos) WithAssertionType(assertionType silver.OriginType) AnalysisInfos {
	return x.copyFields(x.sourceInfos,
		[]*silver.DependencyTypeInfo{silver.NewDependencyTypeInfo(silver.NewDependencyType(x.GetDependencyType().AssumptionType(), assertionType))},
		x.mergeInfos, x.joinInfos, x.nodes)
}

func (x *DependencyAnalysisInfos) ForChunk() *AnalysisInfosForChunks {
	return AnalysisInfos_ForChunk(x)
}
func (x *DependencyAnalysisInfos) ForExhaledChunk() *AnalysisInfosForChunks {
	return AnalysisInfos_ForExhaledChunk(x)
}
func (*DependencyAnalysisInfos) ProductPrefix() string { return "DependencyAnalysisInfos" }
func (x *DependencyAnalysisInfos) ProductElements() []any {
	return []any{x.sourceInfos, x.dependencyTypes, x.mergeInfos, x.joinInfos, x.nodes}
}

// copyFields is the case class `copy` operation: it replaces the constructor parameters.
func (x *DependencyAnalysisInfos) copyFields(sourceInfos []silver.DependencyAnalysisSourceInfo,
	dependencyTypes []*silver.DependencyTypeInfo, mergeInfos []silver.DependencyAnalysisMergeInfo,
	joinInfos []silver.DependencyAnalysisJoinInfo, nodes []silver.Node) *DependencyAnalysisInfos {
	return NewDependencyAnalysisInfos(sourceInfos, dependencyTypes, mergeInfos, joinInfos, nodes)
}

// DependencyAnalysisAxiomInfo is the case class `DependencyAnalysisAxiomInfo(analysisInfos: AnalysisInfos, memberStr: String)`.
type DependencyAnalysisAxiomInfo struct {
    sourceAxiomInfo *sourceAnalysisAxiomOwner
	analysisInfos AnalysisInfos
	memberStr     string
}

// NewDependencyAnalysisAxiomInfo is the constructor of DependencyAnalysisAxiomInfo.
func NewDependencyAnalysisAxiomInfo(analysisInfos AnalysisInfos, memberStr string) *DependencyAnalysisAxiomInfo {
    if n,k:=analysisInfos.(*NoopAnalysisInfosT);k&&n.sourceNoop!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DependencyAnalysisAxiomInfo native constructor held"})}
	return &DependencyAnalysisAxiomInfo{analysisInfos: analysisInfos, memberStr: memberStr}
}

// AnalysisInfos is the param val `analysisInfos`.
func (x *DependencyAnalysisAxiomInfo) AnalysisInfos() AnalysisInfos { x.requireSourceAxiomInfo(); return x.analysisInfos }

// MemberStr is the param val `memberStr`.
func (x *DependencyAnalysisAxiomInfo) MemberStr() string { x.requireSourceAxiomInfo(); return x.memberStr }

func (*DependencyAnalysisAxiomInfo) ProductPrefix() string { return "DependencyAnalysisAxiomInfo" }
func (x *DependencyAnalysisAxiomInfo) ProductElements() []any {
    if x.sourceAxiomInfo!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DependencyAnalysisAxiomInfo raw product held"})}
	return []any{x.analysisInfos, x.memberStr}
}
