// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/decider/PathConditions.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/*
 * Interfaces
 */

/* TODO: 'contains' functionality currently not needed. If removed, 'allAssumptions' could
 *       probably removed as well.
 *       Benchmark runtime difference!
 */

// Mark is the package-level type alias `type Mark = Int` of viper.silicon.decider.
type Mark = int

type RecordedPathConditions interface {
	Is_RecordedPathConditions()
	BranchConditions() []Term
	BranchConditionExps() []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]
	Assumptions() *InsertionOrderedSet[Term]
	AssumptionExps() *InsertionOrderedSet[DebugExp]
	DefiningAssumptions() *InsertionOrderedSet[Term]
	DefiningAssumptionExps() *InsertionOrderedSet[DebugExp]
	Declarations() *InsertionOrderedSet[Decl]
	AnalysisLabels() *InsertionOrderedSet[Term]
	InfeasibilityNodeId() rt.Option[int]
	IsPathMarkedInfeasible() bool

	/** The assumptions and branch conditions, each with the id of the dependency analysis node that assumed it, if any. */
	AssumptionsWithNodeIds() []rt.Tuple2[Term, rt.Option[int]]
	BranchConditionsWithNodeIds() []rt.Tuple2[Term, rt.Option[int]]

	DefinitionsOnly() RecordedPathConditions

	Contains(assumption Term) bool

	Conditionalized() []Term

	ConditionalizedExp() []DebugExp

	Quantified(quantifier Quantifier,
		qvars []*Var,
		triggers []*Trigger,
		name string,
		isGlobal bool,
		ignore Term /* TODO: Hack, implement properly */) ([]Term, []*Quantification)

	QuantifiedExp(quantifier Quantifier,
		qvars []silver.Exp,
		tQvars []*Var,
		triggers []*silver.Trigger,
		tTriggers []*Trigger,
		name string,
		isGlobal bool,
		ignore Term /* TODO: Hack, implement properly, see quantified above */) (*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp])
}

type PathConditionStack interface {
	RecordedPathConditions
	Is_PathConditionStack()
	SetCurrentBranchCondition(condition Term, conditionExp rt.Tuple2[silver.Exp, rt.Option[silver.Exp]])
	Add(assumption Term, nodeId rt.Option[int])
	AddDefinition(assumption Term, nodeId rt.Option[int])
	Add2(declaration Decl)
	PushScope()
	PopScope()
	Mark() Mark
	PopUntilMark(mark Mark)
	MarkPathInfeasible(infeasible bool)
	SetCurrentInfeasibilityNode(node rt.Option[int])
	AddAnalysisLabel(assumption Term, nodeId rt.Option[int])

	StartDebugSubExp()
	FinishDebugSubExp(description string)

	AddDebugExp(e DebugExp)

	AddNonGlobalDebugExp(assumptionDebugExp DebugExp)
	AddGlobalDebugExp(assumptionDebugExp DebugExp)
	After(mark Mark) RecordedPathConditions
	IsEmpty() bool
	Duplicate() PathConditionStack
	/* Public method 'clone' impossible, see https://issues.scala-lang.org/browse/SI-6760 */
}

/*
 * Implementations (mostly mutable!)
 */

// PathConditionStackLayer is the private class PathConditionStackLayer of Scala.
type PathConditionStackLayer struct {
 sourceLayer *sourcePathLayerOwner
	branchCondition                      rt.Option[Term]
	branchConditionExp                   rt.Option[rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]]
	isPathMarkedInfeasible               bool
	infeasibilityNodeId                  rt.Option[int]
	globalAssumptions                    *InsertionOrderedSet[Term]
	nonGlobalAssumptions                 *InsertionOrderedSet[Term]
	globalAssumptionDebugExps            *InsertionOrderedSet[DebugExp]
	nonGlobalAssumptionDebugExps         *InsertionOrderedSet[DebugExp]
	globalDefiningAssumptions            *InsertionOrderedSet[Term]
	nonGlobalDefiningAssumptions         *InsertionOrderedSet[Term]
	globalDefiningAssumptionDebugExps    *InsertionOrderedSet[DebugExp]
	nonGlobalDefiningAssumptionDebugExps *InsertionOrderedSet[DebugExp]
	declarations                         *InsertionOrderedSet[Decl]
	analysisLabels                       *InsertionOrderedSet[Term]
	branchConditionNodeId                rt.Option[int]
	/* Each assumption with the id of the dependency analysis node that assumed it, in the order they were assumed.
	 * Only recorded if the analysis is enabled, such that other runs do not pay for it. */
	globalAssumptionsWithNodeIds    []rt.Tuple2[Term, rt.Option[int]]
	nonGlobalAssumptionsWithNodeIds []rt.Tuple2[Term, rt.Option[int]]

	/* Sub-expressions that are currently being collected (see startDebugSubExp/finishDebugSubExp).
	 * Since the finishDebugSubExp call can happen in a continuation that runs in a deeper layer than
	 * the corresponding startDebugSubExp call (e.g. if the unfolded predicate body branches), a newly pushed
	 * layer starts with a copy of its parent's stack. The copied entries are recorded in
	 * inheritedDebugExps, such that each open debug expression is reported only by the layer that added it.
	 */
	debugExpStack      []*InsertionOrderedSet[DebugExp]
	inheritedDebugExps *InsertionOrderedSet[DebugExp]
}

func NewPathConditionStackLayer() *PathConditionStackLayer {
	return &PathConditionStackLayer{
		branchCondition:                      rt.None[Term](),
		branchConditionExp:                   rt.None[rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]](),
		isPathMarkedInfeasible:               false,
		infeasibilityNodeId:                  rt.None[int](),
		globalAssumptions:                    InsertionOrderedSetObj_Empty[Term](),
		nonGlobalAssumptions:                 InsertionOrderedSetObj_Empty[Term](),
		globalAssumptionDebugExps:            InsertionOrderedSetObj_Empty[DebugExp](),
		nonGlobalAssumptionDebugExps:         InsertionOrderedSetObj_Empty[DebugExp](),
		globalDefiningAssumptions:            InsertionOrderedSetObj_Empty[Term](),
		nonGlobalDefiningAssumptions:         InsertionOrderedSetObj_Empty[Term](),
		globalDefiningAssumptionDebugExps:    InsertionOrderedSetObj_Empty[DebugExp](),
		nonGlobalDefiningAssumptionDebugExps: InsertionOrderedSetObj_Empty[DebugExp](),
		declarations:                         InsertionOrderedSetObj_Empty[Decl](),
		analysisLabels:                       InsertionOrderedSetObj_Empty[Term](),
		branchConditionNodeId:                rt.None[int](),
		globalAssumptionsWithNodeIds:         []rt.Tuple2[Term, rt.Option[int]]{},
		nonGlobalAssumptionsWithNodeIds:      []rt.Tuple2[Term, rt.Option[int]]{},
		debugExpStack:                        []*InsertionOrderedSet[DebugExp]{},
		inheritedDebugExps:                   InsertionOrderedSetObj_Empty[DebugExp](),
	}
}

func (l *PathConditionStackLayer) BranchCondition() rt.Option[Term] { l.requireOrdinarySourcePathLayer(); return l.branchCondition }

func (l *PathConditionStackLayer) BranchConditionExp() rt.Option[rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]] { l.requireOrdinarySourcePathLayer();
	return l.branchConditionExp
}

func (l *PathConditionStackLayer) GlobalAssumptions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathLayer();
	return l.globalAssumptions
}

func (l *PathConditionStackLayer) GlobalDefiningAssumptions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathLayer();
	return l.globalDefiningAssumptions
}

func (l *PathConditionStackLayer) NonGlobalDefiningAssumptions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathLayer();
	return l.nonGlobalDefiningAssumptions
}

func (l *PathConditionStackLayer) NonGlobalAssumptions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathLayer();
	return l.nonGlobalAssumptions
}

func (l *PathConditionStackLayer) GlobalAssumptionDebugExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	return l.globalAssumptionDebugExps
}

func (l *PathConditionStackLayer) GlobalDefiningAssumptionDebugExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	return l.globalDefiningAssumptionDebugExps
}

func (l *PathConditionStackLayer) NonGlobalDefiningAssumptionDebugExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	return l.nonGlobalDefiningAssumptionDebugExps
}

/* Only the debug expressions that have been finalised in this layer; see openDebugExps for the
 * (not yet finished) contents of debugExpStack. */
func (l *PathConditionStackLayer) NonGlobalAssumptionDebugExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	return l.nonGlobalAssumptionDebugExps
}

// DebugExpStack is the public var debugExpStack.
func (l *PathConditionStackLayer) DebugExpStack() []*InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	return l.debugExpStack
}

func (l *PathConditionStackLayer) SetDebugExpStack(v []*InsertionOrderedSet[DebugExp]) { l.requireOrdinarySourcePathLayer();
	l.debugExpStack = v
}

// InheritedDebugExps is the public var inheritedDebugExps.
func (l *PathConditionStackLayer) InheritedDebugExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	return l.inheritedDebugExps
}

func (l *PathConditionStackLayer) SetInheritedDebugExps(v *InsertionOrderedSet[DebugExp]) { l.requireOrdinarySourcePathLayer();
	l.inheritedDebugExps = v
}

func (l *PathConditionStackLayer) Declarations() *InsertionOrderedSet[Decl] { l.requireOrdinarySourcePathLayer(); return l.declarations }

func (l *PathConditionStackLayer) AnalysisLabels() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathLayer();
	return l.analysisLabels
}

func (l *PathConditionStackLayer) AssumptionsWithNodeIds() []rt.Tuple2[Term, rt.Option[int]] { l.requireOrdinarySourcePathLayer();
	if pathConditionsRecordsNodeIds() {
		out := []rt.Tuple2[Term, rt.Option[int]]{}
		out = append(out, l.globalAssumptionsWithNodeIds...)
		out = append(out, l.nonGlobalAssumptionsWithNodeIds...)
		return out
	}
	out := []rt.Tuple2[Term, rt.Option[int]]{}
	for _, a := range l.globalAssumptions.Iterator() {
		out = append(out, rt.T2(a, rt.None[int]()))
	}
	for _, a := range l.nonGlobalAssumptions.Iterator() {
		out = append(out, rt.T2(a, rt.None[int]()))
	}
	return out
}

func (l *PathConditionStackLayer) BranchConditionWithNodeId() rt.Option[rt.Tuple2[Term, rt.Option[int]]] { l.requireOrdinarySourcePathLayer();
	if !l.branchCondition.IsDefined() {
		return rt.None[rt.Tuple2[Term, rt.Option[int]]]()
	}
	return rt.Some(rt.T2(l.branchCondition.Get(), l.branchConditionNodeId))
}

func (l *PathConditionStackLayer) IsPathMarkedInfeasible() bool { l.requireOrdinarySourcePathLayer(); return l.isPathMarkedInfeasible }

func (l *PathConditionStackLayer) MarkPathInfeasible(infeasible bool) { l.requireOrdinarySourcePathLayer();
	l.isPathMarkedInfeasible = infeasible
}

func (l *PathConditionStackLayer) InfeasibilityNodeId() rt.Option[int] { l.requireOrdinarySourcePathLayer();
	return l.infeasibilityNodeId
}

func (l *PathConditionStackLayer) SetInfeasibilityNodeId(id rt.Option[int]) { l.requireOrdinarySourcePathLayer();
	l.infeasibilityNodeId = id
}

func (l *PathConditionStackLayer) Assumptions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathLayer();
	return insertionOrderedSetPlusPlus(l.GlobalAssumptions(), l.NonGlobalAssumptions())
}

func (l *PathConditionStackLayer) AssumptionDebugExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	return insertionOrderedSetPlusPlus(l.GlobalAssumptionDebugExps(), l.NonGlobalAssumptionDebugExps())
}

func (l *PathConditionStackLayer) PathConditions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathLayer();
	out := l.Assumptions()
	if l.branchCondition.IsDefined() {
		out = out.Incl(l.branchCondition.Get())
	}
	return out
}

// OpenDebugExps returns the open (unfinished) debug expressions added in this layer that are still open
// in the layer stillOpenIn (usually the top-most layer). Expressions that have since been finished in a
// higher layer are reported there, as children of the finished expression.
func (l *PathConditionStackLayer) OpenDebugExps(stillOpenIn *InsertionOrderedSet[DebugExp]) *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	if len(l.debugExpStack) == 0 {
		return InsertionOrderedSetObj_Empty[DebugExp]()
	}
	out := []DebugExp{}
	for _, e := range insertionOrderedSetFlatten(l.debugExpStack) {
		if !l.inheritedDebugExps.Contains(e) && stillOpenIn.Contains(e) {
			out = append(out, e)
		}
	}
	return InsertionOrderedSetObj_Apply4[DebugExp](out)
}

func (l *PathConditionStackLayer) DefinitionsOnly() *PathConditionStackLayer { l.requireOrdinarySourcePathLayer();
	result := NewPathConditionStackLayer()
	result.globalAssumptions = l.globalDefiningAssumptions
	result.globalDefiningAssumptions = l.globalDefiningAssumptions
	result.nonGlobalAssumptions = l.nonGlobalDefiningAssumptions
	result.nonGlobalDefiningAssumptions = l.nonGlobalDefiningAssumptions
	result.declarations = l.declarations
	result.globalAssumptionDebugExps = l.globalDefiningAssumptionDebugExps
	result.globalDefiningAssumptionDebugExps = l.globalDefiningAssumptionDebugExps
	result.nonGlobalAssumptionDebugExps = l.nonGlobalDefiningAssumptionDebugExps
	result.nonGlobalDefiningAssumptionDebugExps = l.nonGlobalDefiningAssumptionDebugExps
	result.analysisLabels = l.analysisLabels
	result.globalAssumptionsWithNodeIds = filterNodeIds(l.globalAssumptionsWithNodeIds, l.globalDefiningAssumptions)
	result.nonGlobalAssumptionsWithNodeIds = filterNodeIds(l.nonGlobalAssumptionsWithNodeIds, l.nonGlobalDefiningAssumptions)
	return result
}

// SetBranchCondition is the setter branchCondition_= of the Scala class.
func (l *PathConditionStackLayer) SetBranchCondition(condition Term) { l.requireOrdinarySourcePathLayer();
	rt.Assert(!l.branchCondition.IsDefined(), func() string {
		return fmt.Sprintf("Branch condition is already set (to %s), won't override (with %s).",
			rt.Str(l.branchCondition.Get()), rt.Str(condition))
	})

	l.branchCondition = rt.Some(condition)
}

// SetBranchConditionExp is the setter branchConditionExp_= of the Scala class.
func (l *PathConditionStackLayer) SetBranchConditionExp(condition rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) { l.requireOrdinarySourcePathLayer();
	rt.Assert(!l.branchConditionExp.IsDefined(), func() string {
		return fmt.Sprintf("Branch condition is already set (to %s), won't override (with %s).",
			rt.Str(l.branchConditionExp.Get()), rt.Str(condition))
	})

	l.branchConditionExp = rt.Some(condition)
}

func (l *PathConditionStackLayer) Add(assumption Term, nodeId rt.Option[int]) { l.requireOrdinarySourcePathLayer();
	rt.Assert(!isAnd(assumption), func() string {
		return "Unexpectedly found a conjunction (should have been split): " + rt.Str(assumption)
	})

	/* TODO: Don't record branch conditions as assumptions */

	if PathConditions.IsGlobal(assumption) {
		l.globalAssumptions = l.globalAssumptions.Incl(assumption)
		if pathConditionsRecordsNodeIds() {
			l.globalAssumptionsWithNodeIds = rt.Append(l.globalAssumptionsWithNodeIds, rt.T2(assumption, nodeId))
		}
	} else {
		l.nonGlobalAssumptions = l.nonGlobalAssumptions.Incl(assumption)
		if pathConditionsRecordsNodeIds() {
			l.nonGlobalAssumptionsWithNodeIds = rt.Append(l.nonGlobalAssumptionsWithNodeIds, rt.T2(assumption, nodeId))
		}
	}
}

func pathConditionsRecordsNodeIds() bool {
	return VerifierObj.Config().IsDependencyAnalysisEnabled()
}

/* Branch conditions are assumed unsplit, right after being set, so the first matching assumption is theirs. */
func (l *PathConditionStackLayer) RecordBranchConditionNodeId(assumption Term, nodeId rt.Option[int]) { l.requireOrdinarySourcePathLayer();
	if nodeId.IsDefined() && !l.branchConditionNodeId.IsDefined() && l.branchCondition.IsDefined() && rt.Equal(l.branchCondition.Get(), assumption) {
		l.branchConditionNodeId = nodeId
	}
}

func (l *PathConditionStackLayer) AddAnalysisLabel(assumption Term, nodeId rt.Option[int]) { l.requireOrdinarySourcePathLayer();
	rt.Assert(!isAnd(assumption), func() string {
		return "Unexpectedly found a conjunction (should have been split): " + rt.Str(assumption)
	})
	l.globalAssumptions = l.globalAssumptions.Incl(assumption) // labels are always global
	l.globalDefiningAssumptions = l.globalDefiningAssumptions.Incl(assumption)
	l.analysisLabels = l.analysisLabels.Incl(assumption)
	if pathConditionsRecordsNodeIds() {
		l.globalAssumptionsWithNodeIds = rt.Append(l.globalAssumptionsWithNodeIds, rt.T2(assumption, nodeId))
	}
}

func (l *PathConditionStackLayer) AddNonGlobalDebugExp(debugExp DebugExp) { l.requireOrdinarySourcePathLayer();
	l.nonGlobalAssumptionDebugExps = l.nonGlobalAssumptionDebugExps.Incl(debugExp)
}

func (l *PathConditionStackLayer) AddGlobalDebugExp(debugExp DebugExp) { l.requireOrdinarySourcePathLayer();
	l.globalAssumptionDebugExps = l.globalAssumptionDebugExps.Incl(debugExp)
}

func (l *PathConditionStackLayer) StartDebugSubExp() { l.requireOrdinarySourcePathLayer();
	l.debugExpStack = rt.Prepend(InsertionOrderedSetObj_Empty[DebugExp](), l.debugExpStack)
}

func (l *PathConditionStackLayer) popDebugSubExp() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathLayer();
	res := l.debugExpStack[0]
	l.debugExpStack = l.debugExpStack[1:]
	return res
}

func (l *PathConditionStackLayer) FinishDebugSubExp(description string) { l.requireOrdinarySourcePathLayer();
	children := l.popDebugSubExp()
	if children.Size() > 0 {
		debugExp := DebugExpObj.CreateInstance3(description, children)
		l.AddDebugExp(debugExp)
	}
}

func (l *PathConditionStackLayer) AddDebugExp(e DebugExp) { l.requireOrdinarySourcePathLayer();
	if e.IsGlobal() {
		l.AddGlobalDebugExp(e)
	} else {
		if len(l.debugExpStack) == 0 {
			l.AddNonGlobalDebugExp(e)
		} else {
			// DebugSubExp -> will be attached to another DebugExp later on
			d := l.debugExpStack[0].Incl(e)
			l.debugExpStack = rt.Prepend(d, l.debugExpStack[1:])
		}
	}
}

func (l *PathConditionStackLayer) AddDefinition(assumption Term, nodeId rt.Option[int]) { l.requireOrdinarySourcePathLayer();
	rt.Assert(!isAnd(assumption), func() string {
		return "Unexpectedly found a conjunction (should have been split): " + rt.Str(assumption)
	})

	if PathConditions.IsGlobal(assumption) {
		l.globalAssumptions = l.globalAssumptions.Incl(assumption)
		l.globalDefiningAssumptions = l.globalDefiningAssumptions.Incl(assumption)
		if pathConditionsRecordsNodeIds() {
			l.globalAssumptionsWithNodeIds = rt.Append(l.globalAssumptionsWithNodeIds, rt.T2(assumption, nodeId))
		}
	} else {
		l.nonGlobalAssumptions = l.nonGlobalAssumptions.Incl(assumption)
		l.nonGlobalDefiningAssumptions = l.nonGlobalDefiningAssumptions.Incl(assumption)
		if pathConditionsRecordsNodeIds() {
			l.nonGlobalAssumptionsWithNodeIds = rt.Append(l.nonGlobalAssumptionsWithNodeIds, rt.T2(assumption, nodeId))
		}
	}
}

func (l *PathConditionStackLayer) Add2(declaration Decl) { l.requireOrdinarySourcePathLayer();
	l.declarations = l.declarations.Incl(declaration)
}

func (l *PathConditionStackLayer) Contains(pathCondition Term) bool { l.requireOrdinarySourcePathLayer();
	rt.Assert(!isAnd(pathCondition), func() string {
		return "Unexpectedly found a conjunction (should have been split): " + rt.Str(pathCondition)
	})

	if PathConditions.IsGlobal(pathCondition) {
		/* Assumption: globals are never used as branch conditions */
		return l.globalAssumptions.Contains(pathCondition)
	}
	return l.nonGlobalAssumptions.Contains(pathCondition) || (l.branchCondition.IsDefined() && rt.Equal(l.branchCondition.Get(), pathCondition))
}

// Clone is the Scala clone(): the original and its clone must not share any mutable data, so every
// mutable field is set on the new layer by its own assignment. Immutable values are shared.
func (l *PathConditionStackLayer) Clone() *PathConditionStackLayer { l.requireOrdinarySourcePathLayer();
	c := NewPathConditionStackLayer()
	c.branchCondition = l.branchCondition
	c.branchConditionExp = l.branchConditionExp
	c.isPathMarkedInfeasible = l.isPathMarkedInfeasible
	c.infeasibilityNodeId = l.infeasibilityNodeId
	c.globalAssumptions = l.globalAssumptions
	c.nonGlobalAssumptions = l.nonGlobalAssumptions
	c.globalAssumptionDebugExps = l.globalAssumptionDebugExps
	c.nonGlobalAssumptionDebugExps = l.nonGlobalAssumptionDebugExps
	c.globalDefiningAssumptions = l.globalDefiningAssumptions
	c.nonGlobalDefiningAssumptions = l.nonGlobalDefiningAssumptions
	c.globalDefiningAssumptionDebugExps = l.globalDefiningAssumptionDebugExps
	c.nonGlobalDefiningAssumptionDebugExps = l.nonGlobalDefiningAssumptionDebugExps
	c.declarations = l.declarations
	c.analysisLabels = l.analysisLabels
	c.branchConditionNodeId = l.branchConditionNodeId
	c.globalAssumptionsWithNodeIds = l.globalAssumptionsWithNodeIds
	c.nonGlobalAssumptionsWithNodeIds = l.nonGlobalAssumptionsWithNodeIds
	c.debugExpStack = l.debugExpStack
	c.inheritedDebugExps = l.inheritedDebugExps
	return c
}

func filterNodeIds(ns []rt.Tuple2[Term, rt.Option[int]], keep *InsertionOrderedSet[Term]) []rt.Tuple2[Term, rt.Option[int]] {
	out := []rt.Tuple2[Term, rt.Option[int]]{}
	for _, a := range ns {
		if keep.Contains(a.F1) {
			out = append(out, a)
		}
	}
	return out
}

func isAnd(t Term) bool {
	_, ok := t.(*And)
	return ok
}

// LayeredPathConditionStackLike is the private trait of Scala. It has no state; its members are the
// package functions LayeredPathConditionStackLike_<Name>(layers, ...) below.
type LayeredPathConditionStackLike interface {
	Is_LayeredPathConditionStackLike()
}

func LayeredPathConditionStackLike_BranchConditions(layers []*PathConditionStackLayer) []Term {
	out := []Term{}
	for _, l := range layers {
		if l.BranchCondition().IsDefined() {
			out = append(out, l.BranchCondition().Get())
		}
	}
	return out
}

func LayeredPathConditionStackLike_BranchConditionExps(layers []*PathConditionStackLayer) []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]] {
	out := []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]{}
	for _, l := range layers {
		if l.BranchConditionExp().IsDefined() {
			out = append(out, l.BranchConditionExp().Get())
		}
	}
	return out
}

func LayeredPathConditionStackLike_Assumptions(layers []*PathConditionStackLayer) *InsertionOrderedSet[Term] {
	out := []Term{}
	for _, l := range layers {
		out = append(out, l.Assumptions().Iterator()...)
	}
	return InsertionOrderedSetObj_Apply4[Term](out) // Note: Performance?
}

/* The non-global debug expressions of each layer, including the still-open sub-expressions that were
 * added in that layer. */
func LayeredPathConditionStackLike_NonGlobalDebugExps(layers []*PathConditionStackLayer) []*InsertionOrderedSet[DebugExp] {
 if len(layers)>0 { layers[0].requireOrdinarySourcePathLayer() }
	stillOpen := InsertionOrderedSetObj_Empty[DebugExp]()
	if len(layers) > 0 && len(layers[0].debugExpStack) > 0 {
		stillOpen = InsertionOrderedSetObj_Apply4[DebugExp](insertionOrderedSetFlatten(layers[0].debugExpStack))
	}
	out := []*InsertionOrderedSet[DebugExp]{}
	for _, layer := range layers {
		out = append(out, insertionOrderedSetPlusPlus(layer.NonGlobalAssumptionDebugExps(), layer.OpenDebugExps(stillOpen)))
	}
	return out
}

func LayeredPathConditionStackLike_AssumptionExps(layers []*PathConditionStackLayer) *InsertionOrderedSet[DebugExp] {
	out := []DebugExp{}
	for _, l := range layers {
		out = append(out, l.GlobalAssumptionDebugExps().Iterator()...)
	}
	out = append(out, insertionOrderedSetFlatten(LayeredPathConditionStackLike_NonGlobalDebugExps(layers))...)
	return InsertionOrderedSetObj_Apply4[DebugExp](out) // Note: Performance?
}

func LayeredPathConditionStackLike_DefiningAssumptions(layers []*PathConditionStackLayer) *InsertionOrderedSet[Term] {
	out := []Term{}
	for _, l := range layers {
		out = append(out, l.GlobalDefiningAssumptions().Iterator()...)
	}
	for _, l := range layers {
		out = append(out, l.NonGlobalDefiningAssumptions().Iterator()...)
	}
	return InsertionOrderedSetObj_Apply4[Term](out) // Note: Performance?
}

func LayeredPathConditionStackLike_DefiningAssumptionExps(layers []*PathConditionStackLayer) *InsertionOrderedSet[DebugExp] {
	out := []DebugExp{}
	for _, l := range layers {
		out = append(out, l.GlobalDefiningAssumptionDebugExps().Iterator()...)
	}
	for _, l := range layers {
		out = append(out, l.NonGlobalDefiningAssumptionDebugExps().Iterator()...)
	}
	return InsertionOrderedSetObj_Apply4[DebugExp](out)
}

func LayeredPathConditionStackLike_Declarations(layers []*PathConditionStackLayer) *InsertionOrderedSet[Decl] {
	out := []Decl{}
	for _, l := range layers {
		out = append(out, l.Declarations().Iterator()...)
	}
	return InsertionOrderedSetObj_Apply4[Decl](out) // Note: Performance?
}

func LayeredPathConditionStackLike_AnalysisLabels(layers []*PathConditionStackLayer) *InsertionOrderedSet[Term] {
	out := []Term{}
	for _, l := range layers {
		out = append(out, l.AnalysisLabels().Iterator()...)
	}
	return InsertionOrderedSetObj_Apply4[Term](out)
}

func LayeredPathConditionStackLike_AssumptionsWithNodeIds(layers []*PathConditionStackLayer) []rt.Tuple2[Term, rt.Option[int]] {
	out := []rt.Tuple2[Term, rt.Option[int]]{}
	for _, l := range layers {
		out = append(out, l.AssumptionsWithNodeIds()...)
	}
	return out
}

func LayeredPathConditionStackLike_BranchConditionsWithNodeIds(layers []*PathConditionStackLayer) []rt.Tuple2[Term, rt.Option[int]] {
	out := []rt.Tuple2[Term, rt.Option[int]]{}
	for _, l := range layers {
		if x := l.BranchConditionWithNodeId(); x.IsDefined() {
			out = append(out, x.Get())
		}
	}
	return out
}

func LayeredPathConditionStackLike_IsPathMarkedInfeasible(layers []*PathConditionStackLayer) bool {
	for _, l := range layers {
		if l.IsPathMarkedInfeasible() {
			return true
		}
	}
	return false
}

func LayeredPathConditionStackLike_InfeasibilityNodeId(layers []*PathConditionStackLayer) rt.Option[int] {
	for _, l := range layers {
		if l.InfeasibilityNodeId().IsDefined() {
			return l.InfeasibilityNodeId()
		}
	}
	return rt.None[int]()
}

func LayeredPathConditionStackLike_Contains(layers []*PathConditionStackLayer, assumption Term) bool {
	for _, l := range layers {
		if l.Contains(assumption) {
			return true
		}
	}
	return false
}

func LayeredPathConditionStackLike_Conditionalized(layers []*PathConditionStackLayer) []Term {
	unconditionalTerms := []Term{}
	conditionalTerms := []Term{}
	var implicationLHS Term = TrueObj

	for i := len(layers) - 1; i >= 0; i-- { // layers.reverseIterator
		layer := layers[i]
		unconditionalTerms = append(unconditionalTerms, layer.GlobalAssumptions().Iterator()...)

		if layer.BranchCondition().IsDefined() {
			implicationLHS = AndObj.Apply(implicationLHS, layer.BranchCondition().Get())
		}

		conditionalTerms = append(conditionalTerms, ImpliesObj.Apply(rt.T2[Term, Term](implicationLHS, AndObj.Apply2(layer.NonGlobalAssumptions().Iterator()))))
	}

	return append(unconditionalTerms, conditionalTerms...)
}

func LayeredPathConditionStackLike_ConditionalizedExp(layers []*PathConditionStackLayer) []DebugExp {
	unconditionalTerms := []DebugExp{}
	conditionalTerms := []DebugExp{}
	var implicationLHS Term = TrueObj
	var implicationLHSExp silver.Exp = silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	var implicationLHSExpNew silver.Exp = silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	nonGlobals := LayeredPathConditionStackLike_NonGlobalDebugExps(layers)

	for i := len(layers) - 1; i >= 0; i-- { // layers.zip(nonGlobalDebugExps(layers)).reverseIterator
		layer := layers[i]
		layerNonGlobals := nonGlobals[i]
		unconditionalTerms = append(unconditionalTerms, layer.GlobalAssumptionDebugExps().Iterator()...)

		if layer.BranchConditionExp().IsDefined() {
			condition := layer.BranchConditionExp().Get()
			implicationLHS = AndObj.Apply(implicationLHS, layer.BranchCondition().Get())
			trueLit := silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			if rt.Equal(implicationLHSExp, trueLit) {
				implicationLHSExp = condition.F1
			} else {
				implicationLHSExp = silver.NewAnd(implicationLHSExp, condition.F1, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			}
			if rt.Equal(implicationLHSExpNew, trueLit) {
				implicationLHSExpNew = condition.F2.Get()
			} else {
				implicationLHSExpNew = silver.NewAnd(implicationLHSExpNew, condition.F2.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			}
		}

		trueLit := silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		if !layerNonGlobals.IsEmpty() && !rt.Equal(implicationLHSExp, trueLit) {
			conditionalTerms = append(conditionalTerms, DebugExpObj.CreateImplicationInstance(rt.None[string](), rt.Some(implicationLHSExp), rt.Some(implicationLHSExpNew),
				rt.Some(implicationLHS), false, layerNonGlobals))
		} else {
			conditionalTerms = append(conditionalTerms, layerNonGlobals.Iterator()...)
		}
	}

	return append(unconditionalTerms, conditionalTerms...)
}

/** For each layer (in the order of `layers`), the conjunction of its own branch condition and those of
 * all layers below it, outermost first.
 */
func LayeredPathConditionStackLike_cumulativeBranchConditions(layers []*PathConditionStackLayer) []Term {
	n := len(layers)
	res := make([][]Term, n)
	acc := []Term{}
	for i := n - 1; i >= 0; i-- {
		if layers[i].BranchCondition().IsDefined() {
			acc = rt.Append(acc, layers[i].BranchCondition().Get())
		}
		res[i] = acc
	}
	out := make([]Term, n)
	for i := range res {
		out[i] = AndObj.Apply2(res[i])
	}
	return out
}

func LayeredPathConditionStackLike_Quantified(layers []*PathConditionStackLayer,
	quantifier Quantifier,
	qvars []*Var,
	triggers []*Trigger,
	name string,
	isGlobal bool,
	ignore Term) ([]Term, []*Quantification) {

	globals := []Term{}
	nonGlobals := []*Quantification{}

	ignores := ignore.TopLevelConjuncts()

	/* The assumptions of a layer hold only under the branch conditions of that layer *and* all layers
	 * below it (cf. conditionalized). Using only the layer's own branch condition would drop the guard
	 * for layers that don't have one, e.g. layers pushed by marks inside a quantifier body (#1020).
	 */
	cumulative := LayeredPathConditionStackLike_cumulativeBranchConditions(layers)
	for i, layer := range layers {
		actualBranchCondition := cumulative[i]
		relevantNonGlobals := layer.NonGlobalAssumptions()
		for _, t := range ignores {
			relevantNonGlobals = relevantNonGlobals.Excl(t)
		}
		var trueNonGlobals *InsertionOrderedSet[Term]
		var additionalGlobals *InsertionOrderedSet[Term]
		if !actualBranchCondition.ExistsDefined(func(t Term) (any, bool) {
			if termInVars(qvars, t) {
				return nil, true
			}
			return nil, false
		}) {
			// The branch condition is independent of all quantified variables
			// Any assumptions that are also independent of all quantified variables can be treated as global assumptions.
			trueNonGlobalTerms, unconditionalGlobals := rt.Partition(relevantNonGlobals.Iterator(), func(a Term) bool {
				return a.ExistsDefined(func(t Term) (any, bool) {
					if termInVars(qvars, t) {
						return nil, true
					}
					return nil, false
				})
			})
			trueNonGlobals = InsertionOrderedSetObj_Apply4[Term](trueNonGlobalTerms)
			// The mapped collection is again an InsertionOrderedSet, i.e. equal implications are merged.
			additionalGlobals = InsertionOrderedSetObj_Apply4[Term](rt.Map1(unconditionalGlobals, func(a Term) Term {
				return ImpliesObj.Apply(rt.T2[Term, Term](actualBranchCondition, a))
			}))
		} else {
			trueNonGlobals = relevantNonGlobals
			additionalGlobals = InsertionOrderedSetObj_Empty[Term]()
		}

		globals = append(globals, insertionOrderedSetPlusPlus(layer.GlobalAssumptions(), additionalGlobals).Iterator()...)

		nonGlobals = append(nonGlobals,
			QuantificationObj.Apply5(
				quantifier,
				qvars,
				ImpliesObj.Apply(rt.T2[Term, Term](actualBranchCondition, AndObj.Apply2(trueNonGlobals.Iterator()))),
				triggers,
				name,
				isGlobal))
	}

	return globals, nonGlobals
}

func termInVars(qvars []*Var, t Term) bool {
	for _, v := range qvars {
		if rt.Equal(v, t) {
			return true
		}
	}
	return false
}

func LayeredPathConditionStackLike_QuantifiedExp(layers []*PathConditionStackLayer,
	quantifier Quantifier,
	qvars []silver.Exp,
	tQvars []*Var,
	triggers []*silver.Trigger,
	tTriggers []*Trigger,
	name string,
	isGlobal bool,
	ignore Term) (*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]) {
	globals := InsertionOrderedSetObj_Empty[DebugExp]()
	nonGlobals := InsertionOrderedSetObj_Empty[DebugExp]()

	/* As in quantified: a layer's assumptions are guarded by the branch conditions of all layers below it, too. */
	cumulativeConditions := make([][]*PathConditionStackLayer, len(layers))
	acc := []*PathConditionStackLayer{}
	for i := len(layers) - 1; i >= 0; i-- {
		if layers[i].BranchConditionExp().IsDefined() {
			acc = rt.Append(acc, layers[i])
		}
		cumulativeConditions[i] = acc
	}

	nonGlobalsPerLayer := LayeredPathConditionStackLike_NonGlobalDebugExps(layers)
	for i, layer := range layers {
		layerNonGlobals := nonGlobalsPerLayer[i]
		conditionLayers := cumulativeConditions[i]

		globals = insertionOrderedSetPlusPlus(globals, layer.GlobalAssumptionDebugExps())

		if len(conditionLayers) > 0 {
			nonTrivial := []*PathConditionStackLayer{}
			trueLit := silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			for _, c := range conditionLayers {
				if !rt.Equal(c.BranchConditionExp().Get().F1, trueLit) {
					nonTrivial = append(nonTrivial, c)
				}
			}
			var quantBody *InsertionOrderedSet[DebugExp]
			if len(nonTrivial) == 0 {
				quantBody = layerNonGlobals
			} else {
				origs := []silver.Exp{}
				finals := []silver.Exp{}
				conds := []Term{}
				for _, c := range nonTrivial {
					origs = append(origs, c.BranchConditionExp().Get().F1)
					finals = append(finals, c.BranchConditionExp().Get().F2.Get())
					conds = append(conds, c.BranchCondition().Get())
				}
				quantBody = InsertionOrderedSetObj_Apply4[DebugExp]([]DebugExp{DebugExpObj.CreateImplicationInstance(rt.None[string](),
					rt.Some(Ast.BigAnd(origs)),
					rt.Some(Ast.BigAnd(finals)),
					rt.Some(AndObj.Apply2(conds)), false,
					layerNonGlobals)})
			}

			quantDebugExp := DebugExpObj.CreateQuantifiedInstance(rt.None[string](), false,
				quantBody, rt.Str(quantifier), qvars, tQvars, triggers, tTriggers)
			nonGlobals = nonGlobals.Incl(quantDebugExp)
		} else {
			nonGlobals = nonGlobals.Incl(DebugExpObj.CreateInstance3("quantifiedExp", layerNonGlobals))
		}
	}

	return globals, nonGlobals
}

// DefaultRecordedPathConditions is the class viper.silicon.decider.DefaultRecordedPathConditions.
type DefaultRecordedPathConditions struct {
 sourceRecorded *sourceRecordedPathOwner
	from []*PathConditionStackLayer

	branchConditions            []Term
	branchConditionExps         []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]
	assumptions                 *InsertionOrderedSet[Term]
	assumptionExps              *InsertionOrderedSet[DebugExp]
	definingAssumptions         *InsertionOrderedSet[Term]
	definingAssumptionExps      *InsertionOrderedSet[DebugExp]
	declarations                *InsertionOrderedSet[Decl]
	analysisLabels              *InsertionOrderedSet[Term]
	infeasibilityNodeId         rt.Option[int]
	isPathMarkedInfeasible      bool
	assumptionsWithNodeIds      rt.Lazy[[]rt.Tuple2[Term, rt.Option[int]]]
	branchConditionsWithNodeIds rt.Lazy[[]rt.Tuple2[Term, rt.Option[int]]]
	conditionalized             []Term
	conditionalizedExp          rt.Lazy[[]DebugExp]
}

func NewDefaultRecordedPathConditions(from []*PathConditionStackLayer) *DefaultRecordedPathConditions {
 for _,l:=range from{if l!=nil&&l.sourceLayer!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source RecordedPathConditions native constructor held"})}}
	return &DefaultRecordedPathConditions{
		from:                   from,
		branchConditions:       LayeredPathConditionStackLike_BranchConditions(from),
		branchConditionExps:    LayeredPathConditionStackLike_BranchConditionExps(from),
		assumptions:            LayeredPathConditionStackLike_Assumptions(from),
		assumptionExps:         LayeredPathConditionStackLike_AssumptionExps(from),
		definingAssumptions:    LayeredPathConditionStackLike_DefiningAssumptions(from),
		definingAssumptionExps: LayeredPathConditionStackLike_DefiningAssumptionExps(from),
		declarations:           LayeredPathConditionStackLike_Declarations(from),
		analysisLabels:         LayeredPathConditionStackLike_AnalysisLabels(from),
		infeasibilityNodeId:    LayeredPathConditionStackLike_InfeasibilityNodeId(from),
		isPathMarkedInfeasible: LayeredPathConditionStackLike_IsPathMarkedInfeasible(from),
		conditionalized:        LayeredPathConditionStackLike_Conditionalized(from),
	}
}

func (*DefaultRecordedPathConditions) Is_LayeredPathConditionStackLike() {}

func (d *DefaultRecordedPathConditions) Is_RecordedPathConditions() { d.requireOrdinaryRecordedPath();}

func (d *DefaultRecordedPathConditions) BranchConditions() []Term { d.requireOrdinaryRecordedPath(); return d.branchConditions }

func (d *DefaultRecordedPathConditions) BranchConditionExps() []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]] { d.requireOrdinaryRecordedPath();
	return d.branchConditionExps
}

func (d *DefaultRecordedPathConditions) Assumptions() *InsertionOrderedSet[Term] { d.requireOrdinaryRecordedPath();
	return d.assumptions
}

func (d *DefaultRecordedPathConditions) AssumptionExps() *InsertionOrderedSet[DebugExp] { d.requireOrdinaryRecordedPath();
	return d.assumptionExps
}

func (d *DefaultRecordedPathConditions) DefiningAssumptions() *InsertionOrderedSet[Term] { d.requireOrdinaryRecordedPath();
	return d.definingAssumptions
}

func (d *DefaultRecordedPathConditions) DefiningAssumptionExps() *InsertionOrderedSet[DebugExp] { d.requireOrdinaryRecordedPath();
	return d.definingAssumptionExps
}

func (d *DefaultRecordedPathConditions) Declarations() *InsertionOrderedSet[Decl] { d.requireOrdinaryRecordedPath();
	return d.declarations
}

func (d *DefaultRecordedPathConditions) AnalysisLabels() *InsertionOrderedSet[Term] { d.requireOrdinaryRecordedPath();
	return d.analysisLabels
}

func (d *DefaultRecordedPathConditions) InfeasibilityNodeId() rt.Option[int] { d.requireOrdinaryRecordedPath();
	return d.infeasibilityNodeId
}

func (d *DefaultRecordedPathConditions) IsPathMarkedInfeasible() bool { d.requireOrdinaryRecordedPath();
	return d.isPathMarkedInfeasible
}

// AssumptionsWithNodeIds is the lazy val assumptionsWithNodeIds.
func (d *DefaultRecordedPathConditions) AssumptionsWithNodeIds() []rt.Tuple2[Term, rt.Option[int]] { d.requireOrdinaryRecordedPath();
	return d.assumptionsWithNodeIds.Get(func() []rt.Tuple2[Term, rt.Option[int]] {
		return LayeredPathConditionStackLike_AssumptionsWithNodeIds(d.from)
	})
}

// BranchConditionsWithNodeIds is the lazy val branchConditionsWithNodeIds.
func (d *DefaultRecordedPathConditions) BranchConditionsWithNodeIds() []rt.Tuple2[Term, rt.Option[int]] { d.requireOrdinaryRecordedPath();
	return d.branchConditionsWithNodeIds.Get(func() []rt.Tuple2[Term, rt.Option[int]] {
		return LayeredPathConditionStackLike_BranchConditionsWithNodeIds(d.from)
	})
}

func (d *DefaultRecordedPathConditions) DefinitionsOnly() RecordedPathConditions { d.requireOrdinaryRecordedPath();
	out := make([]*PathConditionStackLayer, len(d.from))
	for i, l := range d.from {
		out[i] = l.DefinitionsOnly()
	}
	return NewDefaultRecordedPathConditions(out)
}

func (d *DefaultRecordedPathConditions) Contains(assumption Term) bool { d.requireOrdinaryRecordedPath();
	return LayeredPathConditionStackLike_Contains(d.from, assumption)
}

func (d *DefaultRecordedPathConditions) Conditionalized() []Term { d.requireOrdinaryRecordedPath(); return d.conditionalized }

// ConditionalizedExp is the lazy val conditionalizedExp.
func (d *DefaultRecordedPathConditions) ConditionalizedExp() []DebugExp { d.requireOrdinaryRecordedPath();
	return d.conditionalizedExp.Get(func() []DebugExp {
		return LayeredPathConditionStackLike_ConditionalizedExp(d.from)
	})
}

func (d *DefaultRecordedPathConditions) Quantified(quantifier Quantifier,
	qvars []*Var,
	triggers []*Trigger,
	name string,
	isGlobal bool,
	ignore Term) ([]Term, []*Quantification) { d.requireOrdinaryRecordedPath();
	return LayeredPathConditionStackLike_Quantified(d.from, quantifier, qvars, triggers, name, isGlobal, ignore)
}

func (d *DefaultRecordedPathConditions) QuantifiedExp(quantifier Quantifier,
	qvars []silver.Exp,
	tQvars []*Var,
	triggers []*silver.Trigger,
	tTriggers []*Trigger,
	name string,
	isGlobal bool,
	ignore Term) (*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]) { d.requireOrdinaryRecordedPath();
	return LayeredPathConditionStackLike_QuantifiedExp(d.from, quantifier, qvars, tQvars, triggers, tTriggers, name, isGlobal, ignore)
}

// LayeredPathConditionStack is the private[decider] class viper.silicon.decider.LayeredPathConditionStack.
type LayeredPathConditionStack struct {
 sourceStack *sourcePathStackOwner
	layers         []*PathConditionStackLayer
	markToLength   rt.Map[Mark, int]
	scopeMarks     []Mark
	markCounter    *Counter
	/* Set of assumptions across all layers. Maintained separately to improve performance. */
	allAssumptions *InsertionOrderedSet[Term]
}

func NewLayeredPathConditionStack() *LayeredPathConditionStack {
	x := &LayeredPathConditionStack{}
	x.layers = []*PathConditionStackLayer{}
	x.markToLength = rt.EmptyMap[Mark, int]()
	x.scopeMarks = []Mark{}
	x.markCounter = NewCounter(0)
	x.allAssumptions = InsertionOrderedSetObj_Empty[Term]()
	x.PushScope() /* Create an initial layer on the stack */
	return x
}

func (*LayeredPathConditionStack) Is_LayeredPathConditionStackLike() {}

func (*LayeredPathConditionStack) Is_RecordedPathConditions() {}

func (*LayeredPathConditionStack) Is_PathConditionStack() {}

func (l *LayeredPathConditionStack) Is_Cloneable() {}

func (l *LayeredPathConditionStack) Layers() []*PathConditionStackLayer { l.requireOrdinarySourcePathStack(); return l.layers }

func (l *LayeredPathConditionStack) SetLayers(v []*PathConditionStackLayer) { l.requireOrdinarySourcePathStack(); l.layers = v }

func (l *LayeredPathConditionStack) SetCurrentBranchCondition(condition Term, conditionExp rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) { l.requireOrdinarySourcePathStack();
	/* TODO: Split condition into top-level conjuncts as well? */

	l.layers[0].SetBranchCondition(condition)
	l.layers[0].SetBranchConditionExp(conditionExp)
}

func (l *LayeredPathConditionStack) MarkPathInfeasible(isInfeasible bool) { l.requireOrdinarySourcePathStack();
	l.layers[0].MarkPathInfeasible(isInfeasible)
}

func (l *LayeredPathConditionStack) IsPathMarkedInfeasible() bool { l.requireOrdinarySourcePathStack();
	for _, layer := range l.layers {
		if layer.IsPathMarkedInfeasible() {
			return true
		}
	}
	return false
}

func (l *LayeredPathConditionStack) SetCurrentInfeasibilityNode(node rt.Option[int]) { l.requireOrdinarySourcePathStack();
	l.layers[0].SetInfeasibilityNodeId(node)
}

func (l *LayeredPathConditionStack) StartDebugSubExp() { l.requireOrdinarySourcePathStack();
	l.layers[0].StartDebugSubExp()
}

func (l *LayeredPathConditionStack) FinishDebugSubExp(description string) { l.requireOrdinarySourcePathStack();
	l.layers[0].FinishDebugSubExp(description)
}

func (l *LayeredPathConditionStack) AddDebugExp(e DebugExp) { l.requireOrdinarySourcePathStack();
	l.layers[0].AddDebugExp(e)
}

func (l *LayeredPathConditionStack) AddNonGlobalDebugExp(assumptionDebugExp DebugExp) { l.requireOrdinarySourcePathStack();
	l.layers[0].AddNonGlobalDebugExp(assumptionDebugExp)
}

func (l *LayeredPathConditionStack) AddGlobalDebugExp(assumptionDebugExp DebugExp) { l.requireOrdinarySourcePathStack();
	l.layers[0].AddGlobalDebugExp(assumptionDebugExp)
}

func (l *LayeredPathConditionStack) Add(assumption Term, nodeId rt.Option[int]) { l.requireOrdinarySourcePathStack();
	/* TODO: Would be cleaner to not add assumptions that are already set as branch conditions */

	tlcs := assumption.TopLevelConjuncts()

	for _, t := range tlcs {
		l.layers[0].Add(t, nodeId)
	}
	l.layers[0].RecordBranchConditionNodeId(assumption, nodeId)
	for _, t := range tlcs {
		l.allAssumptions = l.allAssumptions.Incl(t)
	}
}

func (l *LayeredPathConditionStack) AddDefinition(assumption Term, nodeId rt.Option[int]) { l.requireOrdinarySourcePathStack();
	/* TODO: Would be cleaner to not add assumptions that are already set as branch conditions */

	tlcs := assumption.TopLevelConjuncts()

	for _, t := range tlcs {
		l.layers[0].AddDefinition(t, nodeId)
	}
	for _, t := range tlcs {
		l.allAssumptions = l.allAssumptions.Incl(t)
	}
}

func (l *LayeredPathConditionStack) Add2(declaration Decl) { l.requireOrdinarySourcePathStack();
	l.layers[0].Add2(declaration)
}

func (l *LayeredPathConditionStack) AddAnalysisLabel(assumption Term, nodeId rt.Option[int]) { l.requireOrdinarySourcePathStack();
	l.layers[0].AddAnalysisLabel(assumption, nodeId)
}

func (l *LayeredPathConditionStack) PushScope() { l.requireOrdinarySourcePathStack();
	scopeMark := l.pushLayer()
	l.scopeMarks = rt.Prepend(scopeMark, l.scopeMarks)
}

func (l *LayeredPathConditionStack) PopScope() { l.requireOrdinarySourcePathStack();
	scopeMark := l.scopeMarks[0]
	l.scopeMarks = l.scopeMarks[1:]

	l.popLayersAndRemoveMark(scopeMark)
}

func (l *LayeredPathConditionStack) pushLayer() Mark { l.requireOrdinarySourcePathStack();
	mark := l.markCounter.Next()

	l.markToLength = l.markToLength.Updated(mark, len(l.layers))

	debugExpStackTmp := []*InsertionOrderedSet[DebugExp]{}
	if len(l.layers) > 0 && VerifierObj.Config().EnableDebugging().Apply() {
		debugExpStackTmp = l.layers[0].debugExpStack
	}

	l.layers = rt.Prepend(NewPathConditionStackLayer(), l.layers)

	l.layers[0].debugExpStack = debugExpStackTmp
	if len(debugExpStackTmp) > 0 {
		l.layers[0].inheritedDebugExps = InsertionOrderedSetObj_Apply4[DebugExp](insertionOrderedSetFlatten(debugExpStackTmp))
	}
	return mark
}

func (l *LayeredPathConditionStack) PopUntilMark(mark Mark) { l.requireOrdinarySourcePathStack();
	rt.Assert(l.markToLength.Contains(mark), func() string { return "Cannot pop unknown mark" })
	l.popLayersAndRemoveMark(mark)
}

func (l *LayeredPathConditionStack) popLayersAndRemoveMark(mark Mark) { l.requireOrdinarySourcePathStack();
	targetLength := l.markToLength.Apply(mark)
	dropLength := len(l.layers) - targetLength

	l.markToLength = l.markToLength.Removed(mark)

	//    /* Remove marks pointing to popped layers (including mark itself) */
	//    markToLength = markToLength filter (_._2 < targetLength)
	//      /* TODO: Performance? Do lazily, e.g. when isEmpty is called? */

	i := 0
	l.layers = rt.Tail(
		rt.DropWhile(l.layers, func(layer *PathConditionStackLayer) bool {
			i += 1
			for _, a := range layer.Assumptions().Iterator() {
				l.allAssumptions = l.allAssumptions.Excl(a)
			}
			return i < dropLength
			/* If i < dropLength is false, the current - and last-to-drop - layer won't be
			 * dropped, but its assumptions have already been removed from allAssumptions.
			 * Subsequently taking the tail of the remaining layers results in also
			 * dropping the last layer that needs to be dropped.
			 */
		}))
}

func (l *LayeredPathConditionStack) BranchConditions() []Term { l.requireOrdinarySourcePathStack();
	out := []Term{}
	for _, layer := range l.layers {
		if layer.BranchCondition().IsDefined() {
			out = append(out, layer.BranchCondition().Get())
		}
	}
	return out
}

func (l *LayeredPathConditionStack) BranchConditionExps() []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]] { l.requireOrdinarySourcePathStack();
	out := []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]{}
	for _, layer := range l.layers {
		if layer.BranchConditionExp().IsDefined() {
			out = append(out, layer.BranchConditionExp().Get())
		}
	}
	return out
}

func (l *LayeredPathConditionStack) Assumptions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathStack();
	return l.allAssumptions
}

func (l *LayeredPathConditionStack) AssumptionExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_AssumptionExps(l.layers)
}

func (l *LayeredPathConditionStack) DefiningAssumptionExps() *InsertionOrderedSet[DebugExp] { l.requireOrdinarySourcePathStack();
	out := []DebugExp{}
	for _, layer := range l.layers {
		out = append(out, layer.GlobalDefiningAssumptionDebugExps().Iterator()...)
	}
	for _, layer := range l.layers {
		out = append(out, layer.NonGlobalDefiningAssumptionDebugExps().Iterator()...)
	}
	return InsertionOrderedSetObj_Apply4[DebugExp](out)
}

func (l *LayeredPathConditionStack) Declarations() *InsertionOrderedSet[Decl] { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_Declarations(l.layers) // Note: Performance?
}

func (l *LayeredPathConditionStack) AnalysisLabels() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_AnalysisLabels(l.layers)
}

func (l *LayeredPathConditionStack) InfeasibilityNodeId() rt.Option[int] { l.requireOrdinarySourcePathStack();
	for _, layer := range l.layers {
		if layer.InfeasibilityNodeId().IsDefined() {
			return layer.InfeasibilityNodeId()
		}
	}
	return rt.None[int]()
}

func (l *LayeredPathConditionStack) AssumptionsWithNodeIds() []rt.Tuple2[Term, rt.Option[int]] { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_AssumptionsWithNodeIds(l.layers)
}

func (l *LayeredPathConditionStack) BranchConditionsWithNodeIds() []rt.Tuple2[Term, rt.Option[int]] { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_BranchConditionsWithNodeIds(l.layers)
}

func (l *LayeredPathConditionStack) DefiningAssumptions() *InsertionOrderedSet[Term] { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_DefiningAssumptions(l.layers) // Note: Performance?
}

func (l *LayeredPathConditionStack) Contains(assumption Term) bool { l.requireOrdinarySourcePathStack();
	return l.allAssumptions.Contains(assumption)
}

func (l *LayeredPathConditionStack) Conditionalized() []Term { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_Conditionalized(l.layers)
}

func (l *LayeredPathConditionStack) ConditionalizedExp() []DebugExp { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_ConditionalizedExp(l.layers)
}

func (l *LayeredPathConditionStack) Quantified(quantifier Quantifier,
	qvars []*Var,
	triggers []*Trigger,
	name string,
	isGlobal bool,
	ignore Term) ([]Term, []*Quantification) { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_Quantified(l.layers, quantifier, qvars, triggers, name, isGlobal, ignore)
}

func (l *LayeredPathConditionStack) QuantifiedExp(quantifier Quantifier,
	qvars []silver.Exp,
	tQvars []*Var,
	triggers []*silver.Trigger,
	tTriggers []*Trigger,
	name string,
	isGlobal bool,
	ignore Term) (*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]) { l.requireOrdinarySourcePathStack();
	return LayeredPathConditionStackLike_QuantifiedExp(l.layers, quantifier, qvars, tQvars, triggers, tTriggers, name, isGlobal, ignore)
}

func (l *LayeredPathConditionStack) Mark() Mark { l.requireOrdinarySourcePathStack(); return l.pushLayer() }

func (l *LayeredPathConditionStack) After(mark Mark) RecordedPathConditions { l.requireOrdinarySourcePathStack();
	afterLength := len(l.layers) - l.markToLength.Apply(mark)
	afterLayers := rt.Take(l.layers, afterLength)

	return NewDefaultRecordedPathConditions(afterLayers)
}

func (l *LayeredPathConditionStack) IsEmpty() bool { l.requireOrdinarySourcePathStack();
	for _, layer := range l.layers {
		if layer.BranchCondition().IsDefined() {
			return false
		}
	}
	if !l.allAssumptions.IsEmpty() {
		return false
	}
	marks := l.markToLength.KeySet()
	for _, sm := range l.scopeMarks {
		marks = marks.Minus(sm)
	}
	return marks.IsEmpty()
}

func (l *LayeredPathConditionStack) Duplicate() PathConditionStack { l.requireOrdinarySourcePathStack();
	/* Attention: the original and its clone must not share any mutable data! */

	clonedStack := NewLayeredPathConditionStack()

	/* Sharing immutable data is safe */
	clonedStack.allAssumptions = l.allAssumptions
	clonedStack.markToLength = l.markToLength
	clonedStack.scopeMarks = l.scopeMarks

	/* Mutable data is cloned */
	clonedStack.markCounter = l.markCounter.Clone()
	clonedLayers := make([]*PathConditionStackLayer, len(l.layers))
	for i, layer := range l.layers {
		clonedLayers[i] = layer.Clone()
	}
	clonedStack.layers = clonedLayers

	return clonedStack
}

func (l *LayeredPathConditionStack) DefinitionsOnly() RecordedPathConditions { l.requireOrdinarySourcePathStack();
	result := l.Duplicate().(*LayeredPathConditionStack)
	defs := make([]*PathConditionStackLayer, len(l.layers))
	for i, layer := range l.layers {
		defs[i] = layer.DefinitionsOnly()
	}
	result.layers = defs
	all := []Term{}
	for _, layer := range l.layers {
		all = append(all, layer.GlobalDefiningAssumptions().Iterator()...)
	}
	for _, layer := range l.layers {
		all = append(all, layer.NonGlobalDefiningAssumptions().Iterator()...)
	}
	result.allAssumptions = InsertionOrderedSetObj_Apply4[Term](all)
	return result
}

func (l *LayeredPathConditionStack) String() string { l.requireOrdinarySourcePathStack();
	sb := &strings.Builder{}
	sb.WriteString("LayeredPathConditionStack:\n")
	sep := " " + strings.Repeat("-", 10) + "\n"

	sb.WriteString(sep)

	sb.WriteString(fmt.Sprintf("  height: %d\n", len(l.layers)))
	sb.WriteString("  allAssumptions:\n")
	for _, assumption := range l.allAssumptions.Iterator() {
		sb.WriteString(fmt.Sprintf("    %s\n", rt.Str(assumption)))
	}

	sb.WriteString(sep)

	for _, layer := range l.layers {
		sb.WriteString(fmt.Sprintf("  branch condition: %s\n", rt.Str(layer.BranchCondition())))
		sb.WriteString("  assumptions:\n")
		for _, assumption := range layer.Assumptions().Iterator() {
			sb.WriteString(fmt.Sprintf("    %s\n", rt.Str(assumption)))
		}
	}

	sb.WriteString(sep)

	marks := l.markToLength.KeySet()
	for _, sm := range l.scopeMarks {
		marks = marks.Minus(sm)
	}
	sb.WriteString("  marks:\n")
	for _, m := range marks.ToSeq() {
		sb.WriteString(fmt.Sprintf("    %d -> %d (%v)\n", m, l.markToLength.Apply(m), scopeMarksContainsDeciderPathConditions(l.scopeMarks, m)))
	}

	return sb.String()
}

// PathConditionsT is the companion object viper.silicon.decider.PathConditions.
type PathConditionsT struct{ _ byte }

var PathConditions = &PathConditionsT{}

func (*PathConditionsT) IsGlobal(assumption Term) bool {
	switch x := assumption.(type) {
	case *Quantification:
		return x.IsGlobal()
	case *IsReadPermVar:
		return true
	case *HasDomain:
		return x.IsGlobal()
	case *HasPredicateDomain:
		return x.IsGlobal()
	default:
		return false
	}
}

func scopeMarksContainsDeciderPathConditions(xs []int, m int) bool {
	for _, x := range xs {
		if x == m {
			return true
		}
	}
	return false
}

func insertionOrderedSetFlatten(xs []*InsertionOrderedSet[DebugExp]) []DebugExp {
	out := []DebugExp{}
	for _, s := range xs {
		out = append(out, s.Iterator()...)
	}
	return out
}
