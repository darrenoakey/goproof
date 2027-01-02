// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/Joiner.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type JoinDataEntry[D any] struct {
	s              *State
	data           D
	pathConditions RecordedPathConditions
}

func NewJoinDataEntry[D any](s *State, data D, pathConditions RecordedPathConditions) *JoinDataEntry[D] {
	return &JoinDataEntry[D]{s: s, data: data, pathConditions: pathConditions}
}

func (*JoinDataEntry[D]) Is_JoinDataEntry()        {}
func (*JoinDataEntry[D]) ProductPrefix() string    { return "JoinDataEntry" }
func (e *JoinDataEntry[D]) ProductElements() []any { return []any{e.s, e.data, e.pathConditions} }

func (e *JoinDataEntry[D]) S() *State                              { return e.s }
func (e *JoinDataEntry[D]) Data() D                                { return e.data }
func (e *JoinDataEntry[D]) PathConditions() RecordedPathConditions { return e.pathConditions }

func (e *JoinDataEntry[D]) analysisInfos(v Verifier) AnalysisInfos {
	return v.Decider().DefaultAnalysisInfos().WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("merge", silver.NoPosition), silver.InternalObj)
}

// Instead of merging states by calling State.merge,
// we can directly merge JoinDataEntries to obtain new States,
// and the join data entries themselves provide information about the path conditions to State.merge.
func (e *JoinDataEntry[D]) PathConditionAwareMerge(other *JoinDataEntry[D], v Verifier) *State {
	res := StateObj.Merge2(e.s, e.pathConditions, other.s, other.pathConditions, v, e.analysisInfos(v))
	return v.StateConsolidator(e.s).Consolidate(res, v)
}

func (e *JoinDataEntry[D]) PathConditionAwareMergeWithoutConsolidation(other *JoinDataEntry[D], v Verifier) *State {
	return StateObj.Merge2(e.s, e.pathConditions, other.s, other.pathConditions, v, e.analysisInfos(v))
}

type JoiningRules interface {
	SymbolicExecutionRules
	Is_JoiningRules()
	// Join is the erased form of the generic Scala member join[D, JD]; callers cast with rt.As.
	Join(s *State, v Verifier, analysisInfos AnalysisInfos, resetState bool,
		block func(*State, Verifier, func(*State, any, Verifier) VerificationResult) VerificationResult,
		merge func([]*JoinDataEntry[any]) (*State, any),
		Q func(*State, any, Verifier) VerificationResult) VerificationResult
}

type JoinerT struct {
	SymbolicExecutionRulesBase
}

var Joiner = newJoinerT()

func newJoinerT() *JoinerT {
	x := &JoinerT{}
	x.InitSelf(x)
	return x
}

func (*JoinerT) Is_JoiningRules() {}

func (*JoinerT) Join(s *State, v Verifier, analysisInfos AnalysisInfos, resetState bool,
	block func(*State, Verifier, func(*State, any, Verifier) VerificationResult) VerificationResult,
	merge func([]*JoinDataEntry[any]) (*State, any),
	Q func(*State, any, Verifier) VerificationResult) VerificationResult {
	return joinerJoin[any, any](Joiner.DebugOn(), s, v, analysisInfos, resetState, block, merge, Q)
}

// joinerJoin is the generic body of Scala's joiner.join[D, JD].
// Go methods cannot have type parameters, hence the package-level function.
func joinerJoin[D any, JD any](debugOn bool, s *State, v Verifier, analysisInfos AnalysisInfos, resetState bool,
	block func(*State, Verifier, func(*State, D, Verifier) VerificationResult) VerificationResult,
	merge func([]*JoinDataEntry[D]) (*State, JD),
	Q func(*State, JD, Verifier) VerificationResult) VerificationResult {

	var entries []*JoinDataEntry[D]

	joiningRecord := NewJoiningRecord(s, v.Decider().Pcs())
	uidJoin := v.SymbExLog().OpenScope(joiningRecord)

	first := ExecutionFlowController.Locally(s, v, func(s1 *State, v1 Verifier) VerificationResult {
		preMark := v1.Decider().SetPathConditionMark()
		s2 := s1.Copy(func(c *StateFields) { c.underJoin = true })

		return block(s2, v1, func(s3 *State, data D, v2 Verifier) VerificationResult {
			var s4 *State
			if resetState {
				// In order to prevent mismatches between different final states of the evaluation
				// paths that are to be joined, we reset certain state properties that may have been
				// affected by the evaluation - such as the store (by let-bindings) or the heap (by
				// state consolidations) to their initial values.
				s4 = s3.Copy(func(c *StateFields) {
					c.g = s1.g
					c.h = s1.h
					c.underJoin = s1.underJoin
					// TODO: Evaluation should not affect partiallyConsumedHeap, probably
					c.ssCache = s1.ssCache
					c.partiallyConsumedHeap = s1.partiallyConsumedHeap
					c.invariantContexts = s1.invariantContexts
					c.retrying = s1.retrying
				})
			} else {
				// For more joins, state shouldn't be reset.
				s4 = s3
			}

			entries = append(entries, NewJoinDataEntry(s4, data, v2.Decider().Pcs().After(preMark)))
			return NewSuccess()
		})
	})

	return first.Combine(func() VerificationResult {
		v.SymbExLog().CloseScope(uidJoin)
		if len(entries) == 0 {
			// No block data was collected, which we interpret as all branches through
			// the block being infeasible. In turn, we assume that the overall verification path
			// is infeasible. Instead of calling Q, we therefore terminate this path.
			return NewSuccess()
		}
		sJoined, dataJoined := merge(entries)
		var sJoined2 *State
		if debugOn {
			sJoined2 = v.RecordHeap(sJoined, "nil", StateMerge, v.Decider().Pcs().Duplicate())
		} else {
			sJoined2 = sJoined
		}

		var feasibleBranches []Term
		var feasibleBranchesExp []silver.Exp
		var feasibleBranchesExpNew []silver.Exp

		for _, entry := range entries {
			pcs := entry.pathConditions.Conditionalized()
			pcsExp := rt.None[[]DebugExp]()
			if debugOn {
				pcsExp = rt.Some(entry.pathConditions.ConditionalizedExp())
			}
			comment := "Joined path conditions"
			v.Decider().Prover().Comment(func() string { return comment })
			var pcsDebug rt.Option[DebugExp]
			if debugOn {
				pcsDebug = rt.Some(DebugExpObj.CreateInstance3(comment, InsertionOrderedSetObj_Apply4(pcsExp.Get())))
			}
			v.Decider().Assume4(pcs, pcsDebug, false, analysisInfos)

			feasibleBranches = append([]Term{AndObj.Apply2(entry.pathConditions.BranchConditions())}, feasibleBranches...)
			if debugOn {
				feasibleBranchesExp = append([]silver.Exp{Ast.BigAnd(joinerExps(entry.pathConditions.BranchConditionExps(), false))}, feasibleBranchesExp...)
				feasibleBranchesExpNew = append([]silver.Exp{Ast.BigAnd(joinerExps(entry.pathConditions.BranchConditionExps(), true))}, feasibleBranchesExpNew...)
			}
		}

		// Assume we are in a feasible branch
		var feasibleDebug rt.Option[DebugExp]
		if debugOn {
			feasibleDebug = rt.Some(DebugExpObj.CreateInstance2(rt.Some("Feasible Branches"),
				rt.Some(Ast.BigOr(feasibleBranchesExp)), rt.Some(Ast.BigOr(feasibleBranchesExpNew)), InsertionOrderedSetObj_Empty[DebugExp]()))
		}
		v.Decider().Assume2(OrObj.Apply2(feasibleBranches), feasibleDebug, analysisInfos)
		return Q(sJoined2, dataJoined, v)
	}, false)
}

// joinerExps collects the first (or, when second is set, the second) component of each
// branch-condition expression pair, as the Scala code does with `_._1` / `_._2.get`.
func joinerExps(pairs []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], second bool) []silver.Exp {
	out := make([]silver.Exp, 0, len(pairs))
	for _, p := range pairs {
		if second {
			out = append(out, p.F2.Get())
		} else {
			out = append(out, p.F1)
		}
	}
	return out
}
