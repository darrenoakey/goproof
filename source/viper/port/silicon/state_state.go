// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/State.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// StateFields holds exactly the constructor parameters of State, in source order.
type StateFields struct {
	g                            Store
	h                            Heap
	program                      *silver.Program
	currentMember                rt.Option[silver.Member]
	currentBlock                 rt.Option[rt.Tuple2[string, int]]
	predicateData                rt.Map[string, *PredicateData]
	functionData                 rt.Map[string, *FunctionData]
	oldHeaps                     rt.Map[string, Heap]
	debugOldHeaps                rt.Map[string, *HeapRecord]
	temporaryHeapRecord          rt.Option[rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]]
	parallelizeBranches          bool
	recordVisited                bool
	visited                      []*silver.Predicate
	methodCfg                    *silver.SilverCfg
	invariantContexts            []Heap
	constrainableARPs            *InsertionOrderedSet[*Var]
	quantifiedVariables          []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]
	packagingWandSnapshots       []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]
	retrying                     bool
	underJoin                    bool
	functionRecorder             FunctionRecorder
	conservingSnapshotGeneration bool
	recordPossibleTriggers       bool
	possibleTriggers             rt.Map[silver.Exp, Term]
	triggerExp                   bool
	partiallyConsumedHeap        rt.Option[Heap]
	permissionScalingFactor      Term
	permissionScalingFactorExp   rt.Option[silver.Exp]
	isEvalInOld                  bool
	reserveHeaps                 []Heap
	reserveCfgs                  []*silver.SilverCfg
	exhaleExt                    bool
	isInPackage                  bool
	ssCache                      StateSsCache
	assertReadAccessOnly         bool
	qpFields                     *InsertionOrderedSet[*silver.Field]
	qpPredicates                 *InsertionOrderedSet[*silver.Predicate]
	qpMagicWands                 *InsertionOrderedSet[*MagicWandIdentifier]
	permLocations                *InsertionOrderedSet[silver.Location]
	smCache                      *SnapshotMapCache
	pmCache                      StatePmCache
	smDomainNeeded               bool
	qpTag                        rt.Option[int]
	predicateSnapMap             rt.Map[string, Sort]
	predicateFormalVarMap        rt.Map[string, []*Var]
	retryLevel                   int
	heapDependentTriggers        *InsertionOrderedSet[any]
	moreCompleteExhale           bool
	moreCompleteExhaleQP         bool
	moreJoins                    *rt.EnumValue
}

// State: final case class State(...) extends Mergeable[State]
type State struct {
 sourceInitialState *sourceInitialStateOwner
	StateFields

	// derived vals
	isMethodVerification bool
	mayAssumeUpperBounds bool
	isLastRetry          bool
	isRecordingHeaps     bool
	// lazy val
	relevantQuantifiedVariablesLazy rt.Lazy[[]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]]
}

// NewState builds a State from all constructor parameters (defaults applied at the call sites).
func NewState(
	g Store,
	h Heap,
	program *silver.Program,
	currentMember rt.Option[silver.Member],
	currentBlock rt.Option[rt.Tuple2[string, int]],
	predicateData rt.Map[string, *PredicateData],
	functionData rt.Map[string, *FunctionData],
	oldHeaps rt.Map[string, Heap],
	debugOldHeaps rt.Map[string, *HeapRecord],
	temporaryHeapRecord rt.Option[rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]],
	parallelizeBranches bool,
	recordVisited bool,
	visited []*silver.Predicate,
	methodCfg *silver.SilverCfg,
	invariantContexts []Heap,
	constrainableARPs *InsertionOrderedSet[*Var],
	quantifiedVariables []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]],
	packagingWandSnapshots []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]],
	retrying bool,
	underJoin bool,
	functionRecorder FunctionRecorder,
	conservingSnapshotGeneration bool,
	recordPossibleTriggers bool,
	possibleTriggers rt.Map[silver.Exp, Term],
	triggerExp bool,
	partiallyConsumedHeap rt.Option[Heap],
	permissionScalingFactor Term,
	permissionScalingFactorExp rt.Option[silver.Exp],
	isEvalInOld bool,
	reserveHeaps []Heap,
	reserveCfgs []*silver.SilverCfg,
	exhaleExt bool,
	isInPackage bool,
	ssCache StateSsCache,
	assertReadAccessOnly bool,
	qpFields *InsertionOrderedSet[*silver.Field],
	qpPredicates *InsertionOrderedSet[*silver.Predicate],
	qpMagicWands *InsertionOrderedSet[*MagicWandIdentifier],
	permLocations *InsertionOrderedSet[silver.Location],
	smCache *SnapshotMapCache,
	pmCache StatePmCache,
	smDomainNeeded bool,
	qpTag rt.Option[int],
	predicateSnapMap rt.Map[string, Sort],
	predicateFormalVarMap rt.Map[string, []*Var],
	retryLevel int,
	heapDependentTriggers *InsertionOrderedSet[any],
	moreCompleteExhale bool,
	moreCompleteExhaleQP bool,
	moreJoins *rt.EnumValue,
) *State {
	return newStateFrom(StateFields{
		g: g, h: h, program: program, currentMember: currentMember, currentBlock: currentBlock,
		predicateData: predicateData, functionData: functionData,
		oldHeaps: oldHeaps, debugOldHeaps: debugOldHeaps, temporaryHeapRecord: temporaryHeapRecord,
		parallelizeBranches: parallelizeBranches,
		recordVisited:       recordVisited, visited: visited,
		methodCfg: methodCfg, invariantContexts: invariantContexts,
		constrainableARPs: constrainableARPs, quantifiedVariables: quantifiedVariables,
		packagingWandSnapshots: packagingWandSnapshots, retrying: retrying, underJoin: underJoin,
		functionRecorder: functionRecorder, conservingSnapshotGeneration: conservingSnapshotGeneration,
		recordPossibleTriggers: recordPossibleTriggers, possibleTriggers: possibleTriggers,
		triggerExp:            triggerExp,
		partiallyConsumedHeap: partiallyConsumedHeap, permissionScalingFactor: permissionScalingFactor,
		permissionScalingFactorExp: permissionScalingFactorExp, isEvalInOld: isEvalInOld,
		reserveHeaps: reserveHeaps, reserveCfgs: reserveCfgs, exhaleExt: exhaleExt, isInPackage: isInPackage,
		ssCache: ssCache, assertReadAccessOnly: assertReadAccessOnly,
		qpFields: qpFields, qpPredicates: qpPredicates, qpMagicWands: qpMagicWands, permLocations: permLocations,
		smCache: smCache, pmCache: pmCache, smDomainNeeded: smDomainNeeded, qpTag: qpTag,
		predicateSnapMap: predicateSnapMap, predicateFormalVarMap: predicateFormalVarMap,
		retryLevel: retryLevel, heapDependentTriggers: heapDependentTriggers,
		moreCompleteExhale: moreCompleteExhale, moreCompleteExhaleQP: moreCompleteExhaleQP, moreJoins: moreJoins,
	})
}

// newStateFrom runs the class body of State: computes every derived val.
func newStateFrom(f StateFields) *State {
    if StateObj.sourceState!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source State native constructor held"})};StateObj.sourceNativeState=true
	s := &State{StateFields: f}
	// currentMember being None means we're verifying a CFG; this should behave like verifying a method.
	s.isMethodVerification = f.currentMember.IsEmpty() || func() bool {
		_, isMethod := any(f.currentMember.Get()).(*silver.Method)
		return isMethod
	}()
	s.mayAssumeUpperBounds = f.currentMember.IsEmpty() || func() bool {
		_, isFunction := any(f.currentMember.Get()).(*silver.Function)
		return !isFunction
	}() || VerifierObj.Config().RespectFunctionPrePermAmounts().Apply()
	s.isLastRetry = f.retryLevel == 0
	s.isRecordingHeaps = f.temporaryHeapRecord.IsDefined()
	return s
}

// Copy: def copy(...) on the case class.
func (s *State) Copy(set func(c *StateFields)) *State { s.requireOrdinaryInitialState();
	c := s.StateFields
	set(&c)
	return newStateFrom(c)
}

// ProductPrefix / ProductElements: case class members.
func (*State) Is_Mergeable()         {}
func (*State) ProductPrefix() string { return "State" }
func (s *State) ProductElements() []any { s.requireOrdinaryInitialState();
	f := s.StateFields
	var methodCfg any // null stays an untyped nil
	if f.methodCfg != nil {
		methodCfg = f.methodCfg
	}
	return []any{f.g, f.h, f.program, f.currentMember, f.currentBlock, f.predicateData, f.functionData,
		f.oldHeaps, f.debugOldHeaps, f.temporaryHeapRecord, f.parallelizeBranches, f.recordVisited, f.visited,
		methodCfg, f.invariantContexts, f.constrainableARPs, f.quantifiedVariables, f.packagingWandSnapshots,
		f.retrying, f.underJoin, f.functionRecorder, f.conservingSnapshotGeneration, f.recordPossibleTriggers,
		f.possibleTriggers, f.triggerExp, f.partiallyConsumedHeap, f.permissionScalingFactor,
		f.permissionScalingFactorExp, f.isEvalInOld, f.reserveHeaps, f.reserveCfgs, f.exhaleExt, f.isInPackage,
		f.ssCache, f.assertReadAccessOnly, f.qpFields, f.qpPredicates, f.qpMagicWands, f.permLocations,
		f.smCache, f.pmCache, f.smDomainNeeded, f.qpTag, f.predicateSnapMap, f.predicateFormalVarMap,
		f.retryLevel, f.heapDependentTriggers, f.moreCompleteExhale, f.moreCompleteExhaleQP, f.moreJoins}
}

/*
 * Accessors (case class param vals)
 */

func (s *State) G() Store                                        { s.requireOrdinaryInitialState(); return s.g }
func (s *State) H() Heap                                         { s.requireOrdinaryInitialState(); return s.h }
func (s *State) Program() *silver.Program                        { s.requireOrdinaryInitialState(); return s.program }
func (s *State) CurrentMember() rt.Option[silver.Member]         { s.requireOrdinaryInitialState(); return s.currentMember }
func (s *State) CurrentBlock() rt.Option[rt.Tuple2[string, int]] { s.requireOrdinaryInitialState(); return s.currentBlock }
func (s *State) PredicateData() rt.Map[string, *PredicateData]   { s.requireOrdinaryInitialState(); return s.predicateData }
func (s *State) FunctionData() rt.Map[string, *FunctionData]     { s.requireOrdinaryInitialState(); return s.functionData }
func (s *State) OldHeaps() rt.Map[string, Heap]                  { s.requireOrdinaryInitialState(); return s.oldHeaps }
func (s *State) DebugOldHeaps() rt.Map[string, *HeapRecord]      { s.requireOrdinaryInitialState(); return s.debugOldHeaps }
func (s *State) TemporaryHeapRecord() rt.Option[rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]] { s.requireOrdinaryInitialState();
	return s.temporaryHeapRecord
}
func (s *State) ParallelizeBranches() bool                     { s.requireOrdinaryInitialState(); return s.parallelizeBranches }
func (s *State) RecordVisited() bool                           { s.requireOrdinaryInitialState(); return s.recordVisited }
func (s *State) Visited() []*silver.Predicate                   { s.requireOrdinaryInitialState(); return s.visited }
func (s *State) MethodCfg() *silver.SilverCfg                  { s.requireOrdinaryInitialState(); return s.methodCfg }
func (s *State) InvariantContexts() []Heap                     { s.requireOrdinaryInitialState(); return s.invariantContexts }
func (s *State) ConstrainableARPs() *InsertionOrderedSet[*Var] { s.requireOrdinaryInitialState(); return s.constrainableARPs }
func (s *State) QuantifiedVariables() []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] { s.requireOrdinaryInitialState();
	return s.quantifiedVariables
}
func (s *State) PackagingWandSnapshots() []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] { s.requireOrdinaryInitialState();
	return s.packagingWandSnapshots
}
func (s *State) Retrying() bool                             { s.requireOrdinaryInitialState(); return s.retrying }
func (s *State) UnderJoin() bool                            { s.requireOrdinaryInitialState(); return s.underJoin }
func (s *State) FunctionRecorder() FunctionRecorder         { s.requireOrdinaryInitialState(); return s.functionRecorder }
func (s *State) ConservingSnapshotGeneration() bool         { s.requireOrdinaryInitialState(); return s.conservingSnapshotGeneration }
func (s *State) RecordPossibleTriggers() bool               { s.requireOrdinaryInitialState(); return s.recordPossibleTriggers }
func (s *State) PossibleTriggers() rt.Map[silver.Exp, Term] { s.requireOrdinaryInitialState(); return s.possibleTriggers }
func (s *State) TriggerExp() bool                           { s.requireOrdinaryInitialState(); return s.triggerExp }
func (s *State) PartiallyConsumedHeap() rt.Option[Heap]     { s.requireOrdinaryInitialState(); return s.partiallyConsumedHeap }
func (s *State) PermissionScalingFactor() Term              { s.requireOrdinaryInitialState(); return s.permissionScalingFactor }
func (s *State) PermissionScalingFactorExp() rt.Option[silver.Exp] { s.requireOrdinaryInitialState();
	return s.permissionScalingFactorExp
}
func (s *State) IsEvalInOld() bool                                        { s.requireOrdinaryInitialState(); return s.isEvalInOld }
func (s *State) ReserveHeaps() []Heap                                     { s.requireOrdinaryInitialState(); return s.reserveHeaps }
func (s *State) ReserveCfgs() []*silver.SilverCfg                         { s.requireOrdinaryInitialState(); return s.reserveCfgs }
func (s *State) ExhaleExt() bool                                          { s.requireOrdinaryInitialState(); return s.exhaleExt }
func (s *State) IsInPackage() bool                                        { s.requireOrdinaryInitialState(); return s.isInPackage }
func (s *State) SsCache() StateSsCache                                    { s.requireOrdinaryInitialState(); return s.ssCache }
func (s *State) AssertReadAccessOnly() bool                               { s.requireOrdinaryInitialState(); return s.assertReadAccessOnly }
func (s *State) QpFields() *InsertionOrderedSet[*silver.Field]            { s.requireOrdinaryInitialState(); return s.qpFields }
func (s *State) QpPredicates() *InsertionOrderedSet[*silver.Predicate]    { s.requireOrdinaryInitialState(); return s.qpPredicates }
func (s *State) QpMagicWands() *InsertionOrderedSet[*MagicWandIdentifier] { s.requireOrdinaryInitialState(); return s.qpMagicWands }
func (s *State) PermLocations() *InsertionOrderedSet[silver.Location]     { s.requireOrdinaryInitialState(); return s.permLocations }
func (s *State) SmCache() *SnapshotMapCache                               { s.requireOrdinaryInitialState(); return s.smCache }
func (s *State) PmCache() StatePmCache                                    { s.requireOrdinaryInitialState(); return s.pmCache }
func (s *State) SmDomainNeeded() bool                                     { s.requireOrdinaryInitialState(); return s.smDomainNeeded }
func (s *State) QpTag() rt.Option[int]                                    { s.requireOrdinaryInitialState(); return s.qpTag }
func (s *State) PredicateSnapMap() rt.Map[string, Sort]                   { s.requireOrdinaryInitialState(); return s.predicateSnapMap }
func (s *State) PredicateFormalVarMap() rt.Map[string, []*Var]            { s.requireOrdinaryInitialState(); return s.predicateFormalVarMap }
func (s *State) RetryLevel() int                                          { s.requireOrdinaryInitialState(); return s.retryLevel }
func (s *State) HeapDependentTriggers() *InsertionOrderedSet[any]         { s.requireOrdinaryInitialState(); return s.heapDependentTriggers }
func (s *State) MoreCompleteExhale() bool                                 { s.requireOrdinaryInitialState(); return s.moreCompleteExhale }
func (s *State) MoreCompleteExhaleQP() bool                               { s.requireOrdinaryInitialState(); return s.moreCompleteExhaleQP }
func (s *State) MoreJoins() *rt.EnumValue                                 { s.requireOrdinaryInitialState(); return s.moreJoins }
func (s *State) IsMethodVerification() bool                               { s.requireOrdinaryInitialState(); return s.isMethodVerification }
func (s *State) MayAssumeUpperBounds() bool                               { s.requireOrdinaryInitialState(); return s.mayAssumeUpperBounds }
func (s *State) IsLastRetry() bool                                        { s.requireOrdinaryInitialState(); return s.isLastRetry }
func (s *State) IsRecordingHeaps() bool                                   { s.requireOrdinaryInitialState(); return s.isRecordingHeaps }

// IsUsedAsTrigger: def isUsedAsTrigger(res: ast.Resource): Boolean
func (s *State) IsUsedAsTrigger(res silver.Resource) bool { s.requireOrdinaryInitialState();
	var identifier any = res
	if mw, ok := res.(*silver.MagicWand); ok {
		identifier = MagicWandIdentifierObj.Apply(mw, s.program)
	}
	return s.heapDependentTriggers.Contains(identifier)
}

// IsQuantifiedResource: def isQuantifiedResource(res: ast.Resource): Boolean
func (s *State) IsQuantifiedResource(res silver.Resource) bool { s.requireOrdinaryInitialState();
	switch r := res.(type) {
	case *silver.Field:
		return s.qpFields.Contains(r)
	case *silver.Predicate:
		return s.qpPredicates.Contains(r)
	case *silver.MagicWand:
		return s.qpMagicWands.Contains(MagicWandIdentifierObj.Apply(r, s.program))
	}
	panic(rt.NewMatchError(res))
}

// GetFormalArgVars: def getFormalArgVars(res: ast.Resource, v: Verifier): Seq[Var]
func (s *State) GetFormalArgVars(res silver.Resource, v Verifier) []*Var { s.requireOrdinaryInitialState();
	switch r := res.(type) {
	case *silver.Field:
		return []*Var{Predef.Qr()}
	case *silver.Predicate:
		return s.predicateFormalVarMap.Apply(r.Name())
	case *silver.MagicWand:
		bodyVars := r.SubexpressionsToEvaluate(s.program)
		out := make([]*Var, 0, len(bodyVars))
		for i, bv := range bodyVars {
			out = append(out, VarObj.Apply(rt.Tuple3[Identifier, Sort, bool]{
				F1: IdentifierObj.Apply(fmt.Sprintf("x%d", i)),
				F2: v.SymbolConverter().ToSort(bv.Typ()),
				F3: false,
			}))
		}
		return out
	}
	panic(rt.NewMatchError(res))
}

// GetFormalArgDecls: def getFormalArgDecls(res: ast.Resource): Seq[ast.LocalVarDecl]
func (s *State) GetFormalArgDecls(res silver.Resource) []*silver.LocalVarDecl { s.requireOrdinaryInitialState();
	switch r := res.(type) {
	case *silver.Field:
		return []*silver.LocalVarDecl{silver.NewLocalVarDecl("r", silver.Ref, silver.NoPosition, silver.NoInfo, silver.NoTrafos)}
	case *silver.Predicate:
		return rt.CastSeq[*silver.LocalVarDecl](r.FormalArgs())
	case *silver.MagicWand:
		bodyVars := r.SubexpressionsToEvaluate(s.program)
		out := make([]*silver.LocalVarDecl, 0, len(bodyVars))
		for i, bv := range bodyVars {
			out = append(out, silver.NewLocalVarDecl(fmt.Sprintf("x%d", i), bv.Typ(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
		}
		return out
	}
	panic(rt.NewMatchError(res))
}

// SetCurrentBlock: def setCurrentBlock(b: (String, Integer)) = copy(currentBlock = Some(b))
func (s *State) SetCurrentBlock(b rt.Tuple2[string, int]) *State { s.requireOrdinaryInitialState();
	return s.Copy(func(c *StateFields) { c.currentBlock = rt.Some(b) })
}

// IncCycleCounter: def incCycleCounter(m: ast.Predicate)
func (s *State) IncCycleCounter(m *silver.Predicate) *State { s.requireOrdinaryInitialState();
	if s.recordVisited {
		return s.Copy(func(c *StateFields) { c.visited = append([]*silver.Predicate{m}, s.visited...) })
	}
	return s
}

// DecCycleCounter: def decCycleCounter(m: ast.Member)
func (s *State) DecCycleCounter(m silver.Member) *State { s.requireOrdinaryInitialState();
	if s.recordVisited {
		rt.Require(s.visitedContains(m), nil)
		ms := []*silver.Predicate{}
		others := []*silver.Predicate{}
		for _, p := range s.visited {
			if rt.Equal(p, m) {
				ms = append(ms, p)
			} else {
				others = append(others, p)
			}
		}
		ms = ms[1:]
		return s.Copy(func(c *StateFields) { c.visited = append(append([]*silver.Predicate{}, ms...), others...) })
	}
	return s
}

func (s *State) visitedContains(m silver.Member) bool { s.requireOrdinaryInitialState();
	for _, p := range s.visited {
		if rt.Equal(p, m) {
			return true
		}
	}
	return false
}

// Cycles: def cycles(m: ast.Member) = visited.count(_ == m)
func (s *State) Cycles(m silver.Member) int { s.requireOrdinaryInitialState();
	n := 0
	for _, p := range s.visited {
		if rt.Equal(p, m) {
			n++
		}
	}
	return n
}

// SetConstrainable: def setConstrainable(arps: Iterable[Var], constrainable: Boolean)
func (s *State) SetConstrainable(arps []*Var, constrainable bool) *State { s.requireOrdinaryInitialState();
	newConstrainableARPs := s.constrainableARPs
	if constrainable {
		for _, a := range arps {
			newConstrainableARPs = newConstrainableARPs.Incl(a)
		}
	} else {
		for _, a := range arps {
			newConstrainableARPs = newConstrainableARPs.Excl(a)
		}
	}
	return s.Copy(func(c *StateFields) { c.constrainableARPs = newConstrainableARPs })
}

// ScalePermissionFactor: def scalePermissionFactor(p: Term, exp: Option[ast.Exp])
func (s *State) ScalePermissionFactor(p Term, exp rt.Option[silver.Exp]) *State { s.requireOrdinaryInitialState();
	return s.Copy(func(c *StateFields) {
		c.permissionScalingFactor = PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: p, F2: s.permissionScalingFactor})
		c.permissionScalingFactorExp = s.permissionScalingFactorExp.Map(func(psf silver.Exp) silver.Exp {
			e := exp.Get()
			return silver.NewPermMul(e, psf, e.Pos(), e.Info(), e.ErrT())
		})
	})
}

// Merge: def merge(other: State): State = State.merge(this, other)
func (s *State) Merge(other *State) *State { s.requireOrdinaryInitialState(); return StateObj.Merge(s, other) }

// PreserveAfterLocalEvaluation: def preserveAfterLocalEvaluation(post: State): State
func (s *State) PreserveAfterLocalEvaluation(post *State) *State { s.requireOrdinaryInitialState();
	return StateObj.PreserveAfterLocalEvaluation(s, post)
}

// FunctionRecorderQuantifiedVariables: def functionRecorderQuantifiedVariables(): Seq[(Var, Option[ast.AbstractLocalVar])]
func (s *State) FunctionRecorderQuantifiedVariables() []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] { s.requireOrdinaryInitialState();
	if args, ok := s.functionRecorder.Arguments().Unpack(); ok {
		return args
	}
	return []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]{}
}

// RelevantQuantifiedVariables: def relevantQuantifiedVariables(filterPredicate: Var => Boolean)
func (s *State) RelevantQuantifiedVariables(filterPredicate func(*Var) bool) []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] { s.requireOrdinaryInitialState();
	out := append([]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]{}, s.FunctionRecorderQuantifiedVariables()...)
	for _, x := range s.packagingWandSnapshots {
		if filterPredicate(x.F1) {
			out = append(out, x)
		}
	}
	for _, x := range s.quantifiedVariables {
		if filterPredicate(x.F1) {
			out = append(out, x)
		}
	}
	return out
}

// RelevantQuantifiedVariables2: def relevantQuantifiedVariables(occurringIn: Seq[Term])
func (s *State) RelevantQuantifiedVariables2(occurringIn []Term) []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] { s.requireOrdinaryInitialState();
	return s.RelevantQuantifiedVariables(func(x *Var) bool {
		for _, t := range occurringIn {
			if t.Contains(x) {
				return true
			}
		}
		return false
	})
}

// SubstituteVarsInExp: def substituteVarsInExp(e: ast.Exp): ast.Exp
func (s *State) SubstituteVarsInExp(e silver.Exp) silver.Exp { s.requireOrdinaryInitialState();
	varMapping := rt.EmptyMap[string, rt.Option[silver.Exp]]()
	for _, kv := range s.g.ExpValues().Entries() {
		localVar, finalExp := kv.F1, kv.F2
		varMapping = varMapping.Updated(localVar.Name(), finalExp)
	}
	return silver.Sanitizer.ReplaceFreeVariablesInExpression(e, varMapping.MapValues(func(finalExp rt.Option[silver.Exp]) silver.Exp { return finalExp.Get() }), rt.EmptySet[string]())
}

// RelevantQuantifiedVariables3: lazy val relevantQuantifiedVariables
func (s *State) RelevantQuantifiedVariables3() []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] { s.requireOrdinaryInitialState();
	return s.relevantQuantifiedVariablesLazy.Get(func() []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] {
		out := append([]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]{}, s.FunctionRecorderQuantifiedVariables()...)
		out = append(out, s.packagingWandSnapshots...)
		out = append(out, s.quantifiedVariables...)
		return out
	})
}

// String: override val toString = s"${this.getClass.getSimpleName}(...)"
func (s *State) String() string {s.requireOrdinaryInitialState();return "State(...)"}

/*
 * Heap causes
 */

// HeapCause: sealed trait HeapCause
type HeapCause interface {
	Is_HeapCause()
}

type InhalePreT struct{ _ byte }

func (*InhalePreT) Is_HeapCause()          {}
func (*InhalePreT) ProductPrefix() string  { return "InhalePre" }
func (*InhalePreT) ProductElements() []any { return nil }

var InhalePre = &InhalePreT{}

type ExhalePostT struct{ _ byte }

func (*ExhalePostT) Is_HeapCause()          {}
func (*ExhalePostT) ProductPrefix() string  { return "ExhalePost" }
func (*ExhalePostT) ProductElements() []any { return nil }

var ExhalePost = &ExhalePostT{}

type InhaleInvT struct{ _ byte }

func (*InhaleInvT) Is_HeapCause()          {}
func (*InhaleInvT) ProductPrefix() string  { return "InhaleInv" }
func (*InhaleInvT) ProductElements() []any { return nil }

var InhaleInv = &InhaleInvT{}

type ExhaleInvT struct{ _ byte }

func (*ExhaleInvT) Is_HeapCause()          {}
func (*ExhaleInvT) ProductPrefix() string  { return "ExhaleInv" }
func (*ExhaleInvT) ProductElements() []any { return nil }

var ExhaleInv = &ExhaleInvT{}

type StateMergeT struct{ _ byte }

func (*StateMergeT) Is_HeapCause()          {}
func (*StateMergeT) ProductPrefix() string  { return "StateMerge" }
func (*StateMergeT) ProductElements() []any { return nil }

var StateMerge = &StateMergeT{}

type CreateLabelT struct{ _ byte }

func (*CreateLabelT) Is_HeapCause()          {}
func (*CreateLabelT) ProductPrefix() string  { return "CreateLabel" }
func (*CreateLabelT) ProductElements() []any { return nil }

var CreateLabel = &CreateLabelT{}

type StateConsolidationT struct{ _ byte }

func (*StateConsolidationT) Is_HeapCause()          {}
func (*StateConsolidationT) ProductPrefix() string  { return "StateConsolidation" }
func (*StateConsolidationT) ProductElements() []any { return nil }

var StateConsolidation = &StateConsolidationT{}

// ExecStmt: case class ExecStmt(stmt: ast.Stmt) extends HeapCause
type ExecStmt struct {
	stmt silver.Stmt
}

func NewExecStmt(stmt silver.Stmt) *ExecStmt { return &ExecStmt{stmt: stmt} }

func (x *ExecStmt) Stmt() silver.Stmt      { return x.stmt }
func (*ExecStmt) Is_HeapCause()            {}
func (*ExecStmt) ProductPrefix() string    { return "ExecStmt" }
func (x *ExecStmt) ProductElements() []any { return []any{x.stmt} }

// EvalExp: case class EvalExp(exp: ast.Exp) extends HeapCause
type EvalExp struct {
	exp silver.Exp
}

func NewEvalExp(exp silver.Exp) *EvalExp { return &EvalExp{exp: exp} }

func (x *EvalExp) Exp() silver.Exp        { return x.exp }
func (*EvalExp) Is_HeapCause()            {}
func (*EvalExp) ProductPrefix() string    { return "EvalExp" }
func (x *EvalExp) ProductElements() []any { return []any{x.exp} }

// HeapRecord: case class HeapRecord(heap, parentLabel, cause, branchConds, intermediateHeaps)
type HeapRecord struct {
	heap              Heap
	parentLabel       string
	cause             HeapCause
	branchConds       []rt.Tuple2[silver.Exp, Term]
	intermediateHeaps rt.Map[string, *IntermediateHeapRecord]
}

func NewHeapRecord(heap Heap, parentLabel string, cause HeapCause, branchConds []rt.Tuple2[silver.Exp, Term], intermediateHeaps rt.Map[string, *IntermediateHeapRecord]) *HeapRecord {
	return &HeapRecord{heap: heap, parentLabel: parentLabel, cause: cause, branchConds: branchConds, intermediateHeaps: intermediateHeaps}
}

func (x *HeapRecord) Heap() Heap                                 { return x.heap }
func (x *HeapRecord) ParentLabel() string                        { return x.parentLabel }
func (x *HeapRecord) Cause() HeapCause                           { return x.cause }
func (x *HeapRecord) BranchConds() []rt.Tuple2[silver.Exp, Term] { return x.branchConds }
func (x *HeapRecord) IntermediateHeaps() rt.Map[string, *IntermediateHeapRecord] {
	return x.intermediateHeaps
}
func (*HeapRecord) ProductPrefix() string { return "HeapRecord" }
func (x *HeapRecord) ProductElements() []any {
	return []any{x.heap, x.parentLabel, x.cause, x.branchConds, x.intermediateHeaps}
}

// Copy: case class copy(intermediateHeaps = ...)
func (x *HeapRecord) Copy(intermediateHeaps rt.Map[string, *IntermediateHeapRecord]) *HeapRecord {
	return NewHeapRecord(x.heap, x.parentLabel, x.cause, x.branchConds, intermediateHeaps)
}

// IntermediateHeapRecord: case class IntermediateHeapRecord(heap, intermediateCause, newBranchConds)
type IntermediateHeapRecord struct {
	heap              Heap
	intermediateCause rt.Option[HeapCause]
	newBranchConds    []rt.Tuple2[silver.Exp, Term]
}

func NewIntermediateHeapRecord(heap Heap, intermediateCause rt.Option[HeapCause], newBranchConds []rt.Tuple2[silver.Exp, Term]) *IntermediateHeapRecord {
	return &IntermediateHeapRecord{heap: heap, intermediateCause: intermediateCause, newBranchConds: newBranchConds}
}

func (x *IntermediateHeapRecord) Heap() Heap                              { return x.heap }
func (x *IntermediateHeapRecord) IntermediateCause() rt.Option[HeapCause] { return x.intermediateCause }
func (x *IntermediateHeapRecord) NewBranchConds() []rt.Tuple2[silver.Exp, Term] {
	return x.newBranchConds
}
func (*IntermediateHeapRecord) ProductPrefix() string { return "IntermediateHeapRecord" }
func (x *IntermediateHeapRecord) ProductElements() []any {
	return []any{x.heap, x.intermediateCause, x.newBranchConds}
}

/*
 * State companion
 */

// StateOldHeaps: type OldHeaps = Map[String, Heap]
type StateOldHeaps = rt.Map[string, Heap]

// State.DebugOldHeaps / TemporaryRecord type aliases (expanded at use sites).
type stateDebugOldHeaps = rt.Map[string, *HeapRecord]
type stateTemporaryRecord = rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]

// StateObjT: object State
type StateObjT struct{ _ byte;sourceState *sourceStateModuleOwner;sourceNativeState bool }

var StateObj = &StateObjT{}

// OldHeaps: val OldHeaps = Map. Upstream only applies it to no arguments: OldHeaps() is the empty map.
func (o *StateObjT) OldHeaps() StateOldHeaps {if o.sourceState!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source State OldHeaps raw factory held"})};o.sourceNativeState=true;return rt.EmptyMap[string, Heap]()}

// Merge: def merge(s1: State, s2: State): State
func (*StateObjT) Merge(s1 *State, s2 *State) *State {
    if s1!=nil{s1.requireOrdinaryInitialState()};if s2!=nil{s2.requireOrdinaryInitialState()}
	/* Decompose state s1 */
	f1 := s1.StateFields
	/* Decompose state s2: most values must match those of s1 */
	f2 := s2.StateFields

	// The pattern for s2 binds qpTag1 anew (no backquotes), so qpTag may differ.
	mismatch := false
	if !rt.Equal(f1.g, f2.g) || !rt.Equal(f1.h, f2.h) ||
		!rt.Equal(f1.program, f2.program) || !rt.Equal(f1.currentMember, f2.currentMember) ||
		!rt.Equal(f1.currentBlock, f2.currentBlock) ||
		!rt.Equal(f1.predicateData, f2.predicateData) || !rt.Equal(f1.functionData, f2.functionData) ||
		!rt.Equal(f1.parallelizeBranches, f2.parallelizeBranches) ||
		!rt.Equal(f1.recordVisited, f2.recordVisited) || !rt.Equal(f1.visited, f2.visited) ||
		!rt.Equal(f1.methodCfg, f2.methodCfg) || !rt.Equal(f1.invariantContexts, f2.invariantContexts) ||
		!rt.Equal(f1.retrying, f2.retrying) ||
		!rt.Equal(f1.underJoin, f2.underJoin) ||
		!rt.Equal(f1.conservingSnapshotGeneration, f2.conservingSnapshotGeneration) ||
		!rt.Equal(f1.recordPossibleTriggers, f2.recordPossibleTriggers) ||
		!rt.Equal(f1.partiallyConsumedHeap, f2.partiallyConsumedHeap) ||
		!rt.Equal(f1.permissionScalingFactor, f2.permissionScalingFactor) ||
		!rt.Equal(f1.permissionScalingFactorExp, f2.permissionScalingFactorExp) ||
		!rt.Equal(f1.isEvalInOld, f2.isEvalInOld) ||
		!rt.Equal(f1.reserveHeaps, f2.reserveHeaps) || !rt.Equal(f1.reserveCfgs, f2.reserveCfgs) ||
		!rt.Equal(f1.exhaleExt, f2.exhaleExt) || !rt.Equal(f1.isInPackage, f2.isInPackage) ||
		!rt.Equal(f1.assertReadAccessOnly, f2.assertReadAccessOnly) ||
		!rt.Equal(f1.qpFields, f2.qpFields) || !rt.Equal(f1.qpPredicates, f2.qpPredicates) ||
		!rt.Equal(f1.qpMagicWands, f2.qpMagicWands) || !rt.Equal(f1.permLocations, f2.permLocations) ||
		!rt.Equal(f1.smDomainNeeded, f2.smDomainNeeded) ||
		!rt.Equal(f1.predicateSnapMap, f2.predicateSnapMap) ||
		!rt.Equal(f1.predicateFormalVarMap, f2.predicateFormalVarMap) ||
		!rt.Equal(f1.retryLevel, f2.retryLevel) ||
		!rt.Equal(f1.moreJoins, f2.moreJoins) ||
		!rt.Equal(f1.heapDependentTriggers, f2.heapDependentTriggers) {
		mismatch = true
	}
	if mismatch {
		fmt.Println(rt.Str(s1.possibleTriggers) + rt.Str(s2.possibleTriggers))
		err := &strings.Builder{}
		e1 := s1.ProductElements()
		e2 := s2.ProductElements()
		names := StateObj.productElementNames()
		for ix := 0; ix < len(e1); ix++ {
			if !rt.Equal(e1[ix], e2[ix]) {
				name := ""
				if ix < len(names) {
					name = names[ix]
				}
				fmt.Fprintf(err, "\n- Field index %s not equal.", name)
			}
		}
		panic(rt.NewRuntimeException(fmt.Sprintf("State merging failed: unexpected mismatch between symbolic states: %s", err.String())))
	}

	oldHeaps3 := f1.oldHeaps
	for _, e := range f2.oldHeaps.Entries() {
		oldHeaps3 = oldHeaps3.Updated(e.F1, e.F2)
	}
	debugOldHeaps3 := StateObj.mergeMaps(
		f1.debugOldHeaps, struct{}{}, f2.debugOldHeaps, struct{}{},
		func(record *HeapRecord, _ struct{}) rt.Option[*HeapRecord] {
			return rt.Some(record)
		},
		func(record1 *HeapRecord, _ struct{}, record2 *HeapRecord, _ struct{}) rt.Option[*HeapRecord] {
			inter := record1.intermediateHeaps
			for _, e := range record2.intermediateHeaps.Entries() {
				inter = inter.Updated(e.F1, e.F2)
			}
			return rt.Some(record1.Copy(inter))
		})
	temporaryHeapRecord3 := func() rt.Option[stateTemporaryRecord] {
		t1, t2 := f1.temporaryHeapRecord, f2.temporaryHeapRecord
		if t1.IsDefined() && t2.IsDefined() {
			label1, cause1, pcs1, heaps1 := t1.Get().F1, t1.Get().F2, t1.Get().F3, t1.Get().F4
			label2, cause2 := t2.Get().F1, t2.Get().F2
			heaps2 := t2.Get().F4
			if label1 == label2 && rt.Equal(cause1, cause2) {
				h := heaps1
				for _, e := range heaps2.Entries() {
					h = h.Updated(e.F1, e.F2)
				}
				return rt.Some(rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]{
					F1: label1, F2: cause1, F3: pcs1, F4: h})
			}
			// This case should not occur if heaps have been recorded correctly
			SiliconRunner.Logger().Warn(fmt.Sprintf("Attempted to merge states with different temporary heap records: %s and %s", label1, label2))
			return rt.None[stateTemporaryRecord]()
		}
		if t1.IsDefined() {
			return rt.Some(t1.Get())
		}
		if t2.IsDefined() {
			return rt.Some(t2.Get())
		}
		return rt.None[stateTemporaryRecord]()
	}()
	functionRecorder3 := f1.functionRecorder.Merge(f2.functionRecorder)
	triggerExp3 := f1.triggerExp && f2.triggerExp
	possibleTriggers3 := f1.possibleTriggers
	for _, e := range f2.possibleTriggers.Entries() {
		possibleTriggers3 = possibleTriggers3.Updated(e.F1, e.F2)
	}
	constrainableARPs3 := f1.constrainableARPs
	for _, v := range f2.constrainableARPs.Iterator() {
		constrainableARPs3 = constrainableARPs3.Incl(v)
	}
	quantifiedVariables3 := rt.Distinct(rt.Concat(f1.quantifiedVariables, f2.quantifiedVariables))
	packagingWandSnapshots3 := rt.Distinct(rt.Concat(f1.packagingWandSnapshots, f2.packagingWandSnapshots))

	smCache3 := f1.smCache.Union(f2.smCache)
	pmCache3 := f1.pmCache
	for _, e := range f2.pmCache.Entries() {
		pmCache3 = pmCache3.Updated(e.F1, e.F2)
	}

	ssCache3 := f1.ssCache
	for _, e := range f2.ssCache.Entries() {
		ssCache3 = ssCache3.Updated(e.F1, e.F2)
	}
	moreCompleteExhale3 := f1.moreCompleteExhale || f2.moreCompleteExhale
	moreCompleteExhaleQP3 := f1.moreCompleteExhaleQP || f2.moreCompleteExhaleQP

	return s1.Copy(func(c *StateFields) {
		c.oldHeaps = oldHeaps3
		c.debugOldHeaps = debugOldHeaps3
		c.temporaryHeapRecord = temporaryHeapRecord3
		c.functionRecorder = functionRecorder3
		c.possibleTriggers = possibleTriggers3
		c.triggerExp = triggerExp3
		c.constrainableARPs = constrainableARPs3
		c.quantifiedVariables = quantifiedVariables3
		c.packagingWandSnapshots = packagingWandSnapshots3
		c.ssCache = ssCache3
		c.smCache = smCache3
		c.pmCache = pmCache3
		c.moreCompleteExhale = moreCompleteExhale3
		c.moreCompleteExhaleQP = moreCompleteExhaleQP3
	})
}

// productElementNames: field names of the case class in product order.
func (*StateObjT) productElementNames() []string {
	return []string{"g", "h", "program", "currentMember", "currentBlock", "predicateData", "functionData",
		"oldHeaps", "debugOldHeaps", "temporaryHeapRecord", "parallelizeBranches", "recordVisited", "visited",
		"methodCfg", "invariantContexts", "constrainableARPs", "quantifiedVariables", "packagingWandSnapshots",
		"retrying", "underJoin", "functionRecorder", "conservingSnapshotGeneration", "recordPossibleTriggers",
		"possibleTriggers", "triggerExp", "partiallyConsumedHeap", "permissionScalingFactor",
		"permissionScalingFactorExp", "isEvalInOld", "reserveHeaps", "reserveCfgs", "exhaleExt", "isInPackage",
		"ssCache", "assertReadAccessOnly", "qpFields", "qpPredicates", "qpMagicWands", "permLocations",
		"smCache", "pmCache", "smDomainNeeded", "qpTag", "predicateSnapMap", "predicateFormalVarMap",
		"retryLevel", "heapDependentTriggers", "moreCompleteExhale", "moreCompleteExhaleQP", "moreJoins"}
}

// generateStateMismatchErrorMessage: private def generateStateMismatchErrorMessage(s1: State, s2: State): Nothing
func (*StateObjT) generateStateMismatchErrorMessage(s1 *State, s2 *State) {
    if s1!=nil{s1.requireOrdinaryInitialState()};if s2!=nil{s2.requireOrdinaryInitialState()}
	err := &strings.Builder{}
	e1 := s1.ProductElements()
	e2 := s2.ProductElements()
	names := StateObj.productElementNames()
	for ix := 0; ix < len(e1); ix++ {
		if !rt.Equal(e1[ix], e2[ix]) {
			name := ""
			if ix < len(names) {
				name = names[ix]
			}
			fmt.Fprintf(err, "\n\tField index %s not equal", name)
			fmt.Fprintf(err, "\n\t\t state1: %s", rt.Str(e1[ix]))
			fmt.Fprintf(err, "\n\t\t state2: %s", rt.Str(e2[ix]))
		}
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("State merging failed: unexpected mismatch between symbolic states: %s", err.String())))
}

// mergeMaps: private def mergeMaps[K, V, D](map1, data1, map2, data2)(fOnce)(fTwice): Map[K, V]
//
// Merges two maps based on fOnce, if entry only exists in one map,
// and fTwice if entry exists in both maps.
// Used to merge the Store.
func (*StateObjT) mergeMaps[K, V, D any](map1 rt.Map[K, V], data1 D, map2 rt.Map[K, V], data2 D,
	fOnce func(V, D) rt.Option[V], fTwice func(V, D, V, D) rt.Option[V]) rt.Map[K, V] {
	out := rt.EmptyMap[K, V]()
	for _, e := range map1.Entries() {
		k, v1 := e.F1, e.F2
		var merged rt.Option[V]
		if v2, ok := map2.Lookup(k); ok {
			merged = fTwice(v1, data1, v2, data2)
		} else {
			merged = fOnce(v1, data1)
		}
		if v, ok := merged.Unpack(); ok {
			out = out.Updated(k, v)
		}
	}
	for _, e := range map2.Entries() {
		k, v2 := e.F1, e.F2
		if map1.Contains(k) {
			continue // Already considered in first case: Some(fTwice(v1, c1, v2, c2))
		}
		if v, ok := fOnce(v2, data2).Unpack(); ok {
			out = out.Updated(k, v)
		}
	}
	return out
}

// conditionalizeChunks: private def conditionalizeChunks(h, cond, condExp, v, analysisInfos): Iterable[Chunk]
func (*StateObjT) conditionalizeChunks(h []Chunk, cond Term, condExp rt.Option[silver.Exp], v Verifier, analysisInfos AnalysisInfos) []Chunk {
	out := []Chunk{}
	for _, c := range h {
		switch gc := c.(type) {
		case GeneralChunk:
			out = append(out, v.ChunkFactory().ApplyCondition(gc, cond, condExp, analysisInfos.ForChunk()))
		default:
			panic(rt.NewRuntimeException("Chunk type not conditionalizable."))
		}
	}
	return out
}

// conditionalizeHeap: private def conditionalizeHeap(h, cond, condExp, v, analysisInfos): Heap
func (*StateObjT) conditionalizeHeap(h Heap, cond Term, condExp rt.Option[silver.Exp], v Verifier, analysisInfos AnalysisInfos) Heap {
	return HeapObj.Apply2(StateObj.conditionalizeChunks(h.Values(), cond, condExp, v, analysisInfos))
}

// MergeHeap: merges two heaps together, by putting h1 under condition cond1, and h2 under cond2.
// Assumes that cond1 is the negation of cond2.
func (*StateObjT) MergeHeap(h1 Heap, cond1 Term, cond1Exp rt.Option[silver.Exp], h2 Heap, cond2 Term, cond2Exp rt.Option[silver.Exp], v Verifier, analysisInfos AnalysisInfos) Heap {
	maskChunks1 := []Chunk{}
	generalChunks1 := []Chunk{}
	for _, c := range h1.Values() {
		if _, isMask := c.(*BasicMaskHeapChunk); isMask {
			maskChunks1 = append(maskChunks1, c)
		} else {
			generalChunks1 = append(generalChunks1, c)
		}
	}
	maskChunks2 := []Chunk{}
	generalChunks2 := []Chunk{}
	for _, c := range h2.Values() {
		if _, isMask := c.(*BasicMaskHeapChunk); isMask {
			maskChunks2 = append(maskChunks2, c)
		} else {
			generalChunks2 = append(generalChunks2, c)
		}
	}

	unconditionalHeapChunks := []Chunk{}
	h1HeapChunksToConditionalize := []Chunk{}
	for _, c1 := range generalChunks1 {
		found := false
		for _, c2 := range generalChunks2 {
			if rt.Equal(c2, c1) {
				found = true
				break
			}
		}
		if found {
			unconditionalHeapChunks = append(unconditionalHeapChunks, c1)
		} else {
			h1HeapChunksToConditionalize = append(h1HeapChunksToConditionalize, c1)
		}
	}
	h2HeapChunksToConditionalize := []Chunk{}
	for _, c2 := range generalChunks2 {
		found := false
		for _, c1 := range unconditionalHeapChunks {
			if rt.Equal(c1, c2) {
				found = true
				break
			}
		}
		if !found {
			h2HeapChunksToConditionalize = append(h2HeapChunksToConditionalize, c2)
		}
	}
	h1ConditionalizedHeapChunks := StateObj.conditionalizeChunks(h1HeapChunksToConditionalize, cond1, cond1Exp, v, analysisInfos)
	h2ConditionalizedHeapChunks := StateObj.conditionalizeChunks(h2HeapChunksToConditionalize, cond2, cond2Exp, v, analysisInfos)
	generalResult := HeapObj.Apply2(unconditionalHeapChunks).Plus2(HeapObj.Apply2(h1ConditionalizedHeapChunks)).Plus2(HeapObj.Apply2(h2ConditionalizedHeapChunks))

	map1 := rt.EmptyMap[rt.Tuple2[ResourceID, any], *BasicMaskHeapChunk]()
	for _, c := range maskChunks1 {
		if mc, ok := c.(*BasicMaskHeapChunk); ok {
			map1 = map1.Updated(rt.T2[ResourceID, any](mc.ResourceID(), mc.Resource()), mc)
		}
	}
	map2 := rt.EmptyMap[rt.Tuple2[ResourceID, any], *BasicMaskHeapChunk]()
	for _, c := range maskChunks2 {
		if mc, ok := c.(*BasicMaskHeapChunk); ok {
			map2 = map2.Updated(rt.T2[ResourceID, any](mc.ResourceID(), mc.Resource()), mc)
		}
	}
	keys := map1.PlusPlus(map2).Keys()
	mergedMaskChunks := []Chunk{}
	for _, key := range keys {
		c1, ok1 := map1.Lookup(key)
		c2, ok2 := map2.Lookup(key)
		switch {
		case ok1 && ok2 && rt.Equal(c1, c2):
			mergedMaskChunks = append(mergedMaskChunks, c1)
		case ok1 && ok2:
			mergedMaskChunks = append(mergedMaskChunks, c1.Copy2(
				IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: cond1, F2: c1.Mask(), F3: c2.Mask()}),
				IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: cond1, F2: c1.Heap(), F3: c2.Heap()})))
		case ok1:
			mergedMaskChunks = append(mergedMaskChunks, c1)
		case ok2:
			mergedMaskChunks = append(mergedMaskChunks, c2)
		default:
			panic(rt.NewRuntimeException("unreachable"))
		}
	}

	return generalResult.Plus2(HeapObj.Apply2(mergedMaskChunks))
}

// Merge2: def merge(s1, pc1, s2, pc2, v, analysisInfos): State
func (*StateObjT) Merge2(s1 *State, pc1 RecordedPathConditions, s2 *State, pc2 RecordedPathConditions, v Verifier, analysisInfos AnalysisInfos) *State {
    if s1!=nil{s1.requireOrdinaryInitialState()};if s2!=nil{s2.requireOrdinaryInitialState()}
	withExp := VerifierObj.Config().EnableDebugging().Apply()
	conditions1 := AndObj.Apply2(pc1.BranchConditions())
	var conditions1Exp rt.Option[silver.Exp] = rt.None[silver.Exp]()
	if withExp {
		conditions1Exp = rt.Some(Ast.BigAnd(rt.Map1(pc1.BranchConditionExps(), func(p rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp {
			return p.F2.Get()
		})))
	}
	conditions2 := AndObj.Apply2(pc2.BranchConditions())
	var conditions2Exp rt.Option[silver.Exp] = rt.None[silver.Exp]()
	if withExp {
		conditions2Exp = rt.Some(Ast.BigAnd(rt.Map1(pc2.BranchConditionExps(), func(p rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp {
			return p.F2.Get()
		})))
	}
	return StateObj.Merge3(s1, conditions1, conditions1Exp, s2, conditions2, conditions2Exp, v, analysisInfos)
}

// Merge3: def merge(s1, conditions1, conditions1Exp, s2, conditions2, conditions2Exp, v, analysisInfos): State
//
// Merges two states, by putting s1 under condition conditions1 and s2 under conditions2.
// Assumes that conditions1 and conditions2 are mutually exclusive.
func (*StateObjT) Merge3(s1 *State, conditions1 Term, conditions1Exp rt.Option[silver.Exp], s2 *State, conditions2 Term, conditions2Exp rt.Option[silver.Exp], v Verifier, analysisInfos AnalysisInfos) *State {
    if s1!=nil{s1.requireOrdinaryInitialState()};if s2!=nil{s2.requireOrdinaryInitialState()}
	/* Decompose state s1 */
	f1 := s1.StateFields
	/* Decompose state s2: most values must match those of s1 */
	f2 := s2.StateFields

	g1, h1 := f1.g, f1.h
	g2, h2 := f2.g, f2.h
	program, member := f1.program, f1.currentMember
	block := f1.currentBlock
	predicateData, functionData := f1.predicateData, f1.functionData
	oldHeaps1, oldHeaps2 := f1.oldHeaps, f2.oldHeaps
	debugOldHeaps1, debugOldHeaps2 := f1.debugOldHeaps, f2.debugOldHeaps
	temporaryHeapRecord1, temporaryHeapRecord2 := f1.temporaryHeapRecord, f2.temporaryHeapRecord
	parallelizeBranches1 := f1.parallelizeBranches
	recordVisited1 := f1.recordVisited
	visited1 := f1.visited
	methodCfg1 := f1.methodCfg
	invariantContexts1, invariantContexts2 := f1.invariantContexts, f2.invariantContexts
	retrying1 := f1.retrying
	underJoin1 := f1.underJoin
	functionRecorder1, functionRecorder2 := f1.functionRecorder, f2.functionRecorder
	conservingSnapshotGeneration1 := f1.conservingSnapshotGeneration
	recordPossibleTriggers1 := f1.recordPossibleTriggers
	possibleTriggers1, possibleTriggers2 := f1.possibleTriggers, f2.possibleTriggers
	triggerExp1, triggerExp2 := f1.triggerExp, f2.triggerExp
	partiallyConsumedHeap1, partiallyConsumedHeap2 := f1.partiallyConsumedHeap, f2.partiallyConsumedHeap
	permissionScalingFactor1 := f1.permissionScalingFactor
	permissionScalingFactorExp1 := f1.permissionScalingFactorExp
	isEvalInOld := f1.isEvalInOld
	reserveHeaps1, reserveHeaps2 := f1.reserveHeaps, f2.reserveHeaps
	reserveCfgs1 := f1.reserveCfgs
	exhaleExt1 := f1.exhaleExt
	isInPackage1 := f1.isInPackage
	ssCache1, ssCache2 := f1.ssCache, f2.ssCache
	assertReadAccessOnly1 := f1.assertReadAccessOnly
	qpFields1, qpPredicates1 := f1.qpFields, f1.qpPredicates
	qpMagicWands1 := f1.qpMagicWands
	permResources1 := f1.permLocations
	smCache1, smCache2 := f1.smCache, f2.smCache
	pmCache1, pmCache2 := f1.pmCache, f2.pmCache
	smDomainNeeded1, smDomainNeeded2 := f1.smDomainNeeded, f2.smDomainNeeded
	// The pattern for s2 binds qpTag1 anew (no backquotes), so qpTag may differ; the value of s1 is kept.
	predicateSnapMap1 := f1.predicateSnapMap
	predicateFormalVarMap1 := f1.predicateFormalVarMap
	retryLevel := f1.retryLevel
	// moreCompleteExhale and moreCompleteExhaleQP may differ; as upstream, the values of s1 are kept.
	moreJoins := f1.moreJoins
	useHeapTriggers := f1.heapDependentTriggers

	// Matching conditions of the s2 pattern: values that must match those of s1
	matches := rt.Equal(program, f2.program) &&
		rt.Equal(member, f2.currentMember) &&
		rt.Equal(block, f2.currentBlock) &&
		rt.Equal(predicateData, f2.predicateData) &&
		rt.Equal(functionData, f2.functionData) &&
		parallelizeBranches1 == f2.parallelizeBranches &&
		recordVisited1 == f2.recordVisited &&
		rt.Equal(visited1, f2.visited) &&
		rt.Equal(methodCfg1, f2.methodCfg) &&
		rt.Equal(retrying1, f2.retrying) &&
		rt.Equal(underJoin1, f2.underJoin) &&
		conservingSnapshotGeneration1 == f2.conservingSnapshotGeneration &&
		recordPossibleTriggers1 == f2.recordPossibleTriggers &&
		rt.Equal(permissionScalingFactor1, f2.permissionScalingFactor) &&
		rt.Equal(permissionScalingFactorExp1, f2.permissionScalingFactorExp) &&
		isEvalInOld == f2.isEvalInOld &&
		rt.Equal(reserveCfgs1, f2.reserveCfgs) &&
		exhaleExt1 == f2.exhaleExt &&
		isInPackage1 == f2.isInPackage &&
		assertReadAccessOnly1 == f2.assertReadAccessOnly &&
		rt.Equal(qpFields1, f2.qpFields) &&
		rt.Equal(qpPredicates1, f2.qpPredicates) &&
		rt.Equal(qpMagicWands1, f2.qpMagicWands) &&
		rt.Equal(permResources1, f2.permLocations) &&
		rt.Equal(predicateSnapMap1, f2.predicateSnapMap) &&
		rt.Equal(predicateFormalVarMap1, f2.predicateFormalVarMap) &&
		retryLevel == f2.retryLevel &&
		rt.Equal(useHeapTriggers, f2.heapDependentTriggers) &&
		rt.Equal(moreJoins, f2.moreJoins)
	if !matches {
		fmt.Println("Error at new merge function:")
		StateObj.generateStateMismatchErrorMessage(s1, s2)
		return nil
	}

	debugOldHeaps3 := StateObj.mergeMaps(
		debugOldHeaps1, struct{}{}, debugOldHeaps2, struct{}{},
		func(record *HeapRecord, _ struct{}) rt.Option[*HeapRecord] {
			return rt.Some(record)
		},
		func(record1 *HeapRecord, _ struct{}, record2 *HeapRecord, _ struct{}) rt.Option[*HeapRecord] {
			inter := record1.intermediateHeaps
			for _, e := range record2.intermediateHeaps.Entries() {
				inter = inter.Updated(e.F1, e.F2)
			}
			return rt.Some(record1.Copy(inter))
		})
	temporaryHeapRecord3 := func() rt.Option[stateTemporaryRecord] {
		t1, t2 := temporaryHeapRecord1, temporaryHeapRecord2
		if t1.IsDefined() && t2.IsDefined() {
			label1, cause1, pcs1, heaps1 := t1.Get().F1, t1.Get().F2, t1.Get().F3, t1.Get().F4
			label2, cause2 := t2.Get().F1, t2.Get().F2
			heaps2 := t2.Get().F4
			if label1 == label2 && rt.Equal(cause1, cause2) {
				h := heaps1
				for _, e := range heaps2.Entries() {
					h = h.Updated(e.F1, e.F2)
				}
				return rt.Some(rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]{
					F1: label1, F2: cause1, F3: pcs1, F4: h})
			}
			// This case should not occur if heaps have been recorded correctly
			SiliconRunner.Logger().Warn(fmt.Sprintf("Attempted to merge states with different temporary heap records: %s and %s", label1, label2))
			return rt.None[stateTemporaryRecord]()
		}
		if t1.IsDefined() {
			return rt.Some(t1.Get())
		}
		if t2.IsDefined() {
			return rt.Some(t2.Get())
		}
		return rt.None[stateTemporaryRecord]()
	}()
	functionRecorder3 := functionRecorder1.Merge(functionRecorder2)
	triggerExp3 := triggerExp1 && triggerExp2
	possibleTriggers3 := possibleTriggers1
	for _, e := range possibleTriggers2.Entries() {
		possibleTriggers3 = possibleTriggers3.Updated(e.F1, e.F2)
	}
	constrainableARPs3 := f1.constrainableARPs
	for _, v := range f2.constrainableARPs.Iterator() {
		constrainableARPs3 = constrainableARPs3.Incl(v)
	}

	smDomainNeeded3 := smDomainNeeded1 || smDomainNeeded2

	mergeStore := func(g1 Store, g2 Store) Store {
		type conds = rt.Tuple2[Term, rt.Option[silver.Exp]]
		m := StateObj.mergeMaps(
			g1.Values(), rt.Tuple2[Term, rt.Option[silver.Exp]]{F1: conditions1, F2: conditions1Exp},
			g2.Values(), rt.Tuple2[Term, rt.Option[silver.Exp]]{F1: conditions2, F2: conditions2Exp},
			func(_ rt.Tuple2[Term, rt.Option[silver.Exp]], _ conds) rt.Option[rt.Tuple2[Term, rt.Option[silver.Exp]]] {
				// If store entry is only on one branch, we can safely discard it.
				return rt.None[rt.Tuple2[Term, rt.Option[silver.Exp]]]()
			},
			func(v1 rt.Tuple2[Term, rt.Option[silver.Exp]], cond1 conds, v2 rt.Tuple2[Term, rt.Option[silver.Exp]], cond2 conds) rt.Option[rt.Tuple2[Term, rt.Option[silver.Exp]]] {
				if rt.Equal(v1.F1, v2.F1) {
					// Trivial: Both entries are the same.
					return rt.Some(v1)
				}
				rt.Assert(rt.Equal(v1.F1.Sort(), v2.F1.Sort()), nil)
				ite := IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: cond1.F1, F2: v1.F1, F3: v2.F1})
				exp := cond1.F2.Map(func(c1 silver.Exp) silver.Exp {
					return silver.NewCondExp(c1, v1.F2.Get(), v2.F2.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				})
				return rt.Some(rt.Tuple2[Term, rt.Option[silver.Exp]]{F1: ite, F2: exp})
			})
		return StoreObj.Apply6(m)
	}

	g3 := mergeStore(g1, g2)

	h3 := StateObj.MergeHeap(h1, conditions1, conditions1Exp, h2, conditions2, conditions2Exp, v, analysisInfos)

	partiallyConsumedHeap3 := func() rt.Option[Heap] {
		switch {
		case partiallyConsumedHeap1.IsEmpty() && partiallyConsumedHeap2.IsEmpty():
			return rt.None[Heap]()
		case partiallyConsumedHeap1.IsDefined() && partiallyConsumedHeap2.IsEmpty():
			return rt.Some(StateObj.conditionalizeHeap(partiallyConsumedHeap1.Get(), conditions1, conditions1Exp, v, analysisInfos))
		case partiallyConsumedHeap1.IsEmpty() && partiallyConsumedHeap2.IsDefined():
			return rt.Some(StateObj.conditionalizeHeap(partiallyConsumedHeap2.Get(), conditions2, conditions2Exp, v, analysisInfos))
		default:
			return rt.Some(StateObj.MergeHeap(
				partiallyConsumedHeap1.Get(), conditions1, conditions1Exp,
				partiallyConsumedHeap2.Get(), conditions2, conditions2Exp,
				v, analysisInfos))
		}
	}()

	oldHeaps3 := StateObj.mergeMaps(
		oldHeaps1, rt.Tuple2[Term, rt.Option[silver.Exp]]{F1: conditions1, F2: conditions1Exp},
		oldHeaps2, rt.Tuple2[Term, rt.Option[silver.Exp]]{F1: conditions2, F2: conditions2Exp},
		func(_ Heap, _ rt.Tuple2[Term, rt.Option[silver.Exp]]) rt.Option[Heap] {
			return rt.None[Heap]()
		},
		func(heap1 Heap, cond1 rt.Tuple2[Term, rt.Option[silver.Exp]], heap2 Heap, cond2 rt.Tuple2[Term, rt.Option[silver.Exp]]) rt.Option[Heap] {
			return rt.Some(StateObj.MergeHeap(heap1, cond1.F1, cond1.F2, heap2, cond2.F1, cond2.F2, v, analysisInfos))
		})

	rt.Assert(len(invariantContexts1) == len(invariantContexts2), nil)
	invariantContexts3 := make([]Heap, 0, len(invariantContexts1))
	for i, ih1 := range invariantContexts1 {
		if i >= len(invariantContexts2) {
			break
		}
		invariantContexts3 = append(invariantContexts3, StateObj.MergeHeap(ih1, conditions1, conditions1Exp, invariantContexts2[i], conditions2, conditions2Exp, v, analysisInfos))
	}

	rt.Assert(len(reserveHeaps1) == len(reserveHeaps2), nil)
	reserveHeaps3 := make([]Heap, 0, len(reserveHeaps1))
	for i, rh1 := range reserveHeaps1 {
		if i >= len(reserveHeaps2) {
			break
		}
		reserveHeaps3 = append(reserveHeaps3, StateObj.MergeHeap(rh1, conditions1, conditions1Exp, reserveHeaps2[i], conditions2, conditions2Exp, v, analysisInfos))
	}

	ssCache3 := ssCache1
	for _, e := range ssCache2.Entries() {
		ssCache3 = ssCache3.Updated(e.F1, e.F2)
	}
	smCache3 := smCache1.Union(smCache2)
	pmCache3 := pmCache1
	for _, e := range pmCache2.Entries() {
		pmCache3 = pmCache3.Updated(e.F1, e.F2)
	}

	s3 := s1.Copy(func(c *StateFields) {
		c.functionRecorder = functionRecorder3
		c.possibleTriggers = possibleTriggers3
		c.triggerExp = triggerExp3
		c.constrainableARPs = constrainableARPs3
		c.ssCache = ssCache3
		c.smCache = smCache3
		c.pmCache = pmCache3
		c.g = g3
		c.h = h3
		c.oldHeaps = oldHeaps3
		c.debugOldHeaps = debugOldHeaps3
		c.temporaryHeapRecord = temporaryHeapRecord3
		c.partiallyConsumedHeap = partiallyConsumedHeap3
		c.smDomainNeeded = smDomainNeeded3
		c.invariantContexts = invariantContexts3
		c.reserveHeaps = reserveHeaps3
	})

	return s3
}

// PreserveAfterLocalEvaluation: def preserveAfterLocalEvaluation(pre: State, post: State): State
func (*StateObjT) PreserveAfterLocalEvaluation(pre *State, post *State) *State {
    if pre!=nil{pre.requireOrdinaryInitialState()};if post!=nil{post.requireOrdinaryInitialState()}
	return pre.Copy(func(c *StateFields) {
		c.debugOldHeaps = post.debugOldHeaps
		c.temporaryHeapRecord = post.temporaryHeapRecord
		c.functionRecorder = post.functionRecorder
		c.possibleTriggers = post.possibleTriggers
		c.smCache = post.smCache
		c.constrainableARPs = post.constrainableARPs
	})
}

// ConflictFreeUnionOrAbort: def conflictFreeUnionOrAbort[K, V](m1: Map[K, V], m2: Map[K, V]): Map[K, V]
func (*StateObjT) ConflictFreeUnionOrAbort[K, V any](m1 rt.Map[K, V], m2 rt.Map[K, V]) rt.Map[K, V] {
	m3, conflicts := UtilsPkg.ConflictFreeUnion(m1, m2)
	if conflicts.IsEmpty() {
		return m3
	}
	panic(rt.NewRuntimeException("Unexpected mismatch between contexts"))
}

// Merge4: def merge[M <: Mergeable[M]](candidate1: Option[M], candidate2: Option[M]): Option[M]
func (*StateObjT) Merge4[M Mergeable[M]](candidate1 rt.Option[M], candidate2 rt.Option[M]) rt.Option[M] {
	if candidate1.IsDefined() && candidate2.IsDefined() {
		return rt.Some(candidate1.Get().Merge(candidate2.Get()))
	}
	if candidate1.IsEmpty() && candidate2.IsEmpty() {
		return rt.None[M]()
	}
	panic(rt.NewRuntimeException("Unexpected mismatch between contexts"))
}
