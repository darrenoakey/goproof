// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/Brancher.scala

package silicon

import (
	"fmt"
	"os"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type BranchingRules interface {
	SymbolicExecutionRules
	Is_BranchingRules()
	// Branch takes every argument of Scala's parameter lists in order. The default
	// value of fromShortCircuitingAnd is passed explicitly by callers.
	Branch(s *State,
		condition Term,
		conditionExp rt.Tuple2[silver.Exp, rt.Option[silver.Exp]],
		v Verifier,
		analysisInfos AnalysisInfos,
		fromShortCircuitingAnd bool,
		fTrue func(*State, Verifier) VerificationResult,
		fFalse func(*State, Verifier) VerificationResult) VerificationResult
}

type BrancherT struct {
	SymbolicExecutionRulesBase
}

var Brancher = newBrancherT()

func newBrancherT() *BrancherT {
	x := &BrancherT{}
	x.InitSelf(x)
	return x
}

func (*BrancherT) Is_BranchingRules() {}

func (b *BrancherT) Branch(s *State,
	condition Term,
	conditionExp rt.Tuple2[silver.Exp, rt.Option[silver.Exp]],
	v Verifier,
	analysisInfos AnalysisInfos,
	fromShortCircuitingAnd bool,
	fThen func(*State, Verifier) VerificationResult,
	fElse func(*State, Verifier) VerificationResult) VerificationResult {

	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return false }, true, func() AnalysisInfos {
		return v.Decider().AnalysisHooks().EnterNode(analysisInfos, conditionExp.F1.Info(), conditionExp.F1)
	}) {
		return fThen(s, v).Combine(func() VerificationResult { return fElse(s, v) }, false)
	}

	negatedCondition := NotObj.Apply(condition)
	negatedConditionExp := silver.NewNot(conditionExp.F1, conditionExp.F1.Pos(), conditionExp.F1.Info(), silver.NoTrafos)
	negatedConditionExpNew := rt.None[silver.Exp]()
	if ce, ok := conditionExp.F2.Unpack(); ok {
		negatedConditionExpNew = rt.Some[silver.Exp](silver.NewNot(ce, ce.Pos(), ce.Info(), silver.NoTrafos))
	}

	// Skip path feasibility check if one of the following holds:
	//   (1) the branching is due to the short-circuiting evaluation of a conjunction
	//   (2) the branch condition contains a quantified variable
	// Note that the snapshot of the LHS of a wand that is being packaged (s.packagingWandSnapshots) is
	// not considered a quantified variable here: a branch that is infeasible for the (symbolic) LHS
	// cannot be taken when the wand is applied either, see MagicWandSupporter.packageWand.
	allQuantifiedVariables := s.QuantifiedVariables()
	skipPathFeasibilityCheck := fromShortCircuitingAnd
	if !skipPathFeasibilityCheck && len(allQuantifiedVariables) > 0 {
		freeVars := condition.FreeVariables()
		for _, qv := range allQuantifiedVariables {
			if freeVars.Contains(qv.F1) {
				skipPathFeasibilityCheck = true
				break
			}
		}
	}

	analysisInfos1 := v.Decider().AnalysisHooks().EnterNode(analysisInfos, conditionExp.F1.Info(), conditionExp.F1)

	// True if the then-branch is to be explored
	executeThenBranch := skipPathFeasibilityCheck ||
		!v.Decider().Check(negatedCondition, VerifierObj.Config().CheckTimeout().Apply(), analysisInfos1.OverrideDependencyType2(silver.InternalObj).WithMergeInfo(silver.NewNoDependencyAnalysisMerge()))

	// False if the then-branch is to be explored
	executeElseBranch := !executeThenBranch /* Assumes that ast least one branch is feasible */ ||
		skipPathFeasibilityCheck ||
		!v.Decider().Check(condition, VerifierObj.Config().CheckTimeout().Apply(), analysisInfos1.OverrideDependencyType2(silver.InternalObj).WithMergeInfo(silver.NewNoDependencyAnalysisMerge()))

	parallelizeElseBranch := s.ParallelizeBranches() && executeThenBranch && executeElseBranch

	//    val additionalPaths =
	//      if (executeThenBranch && exploreFalseBranch) 1
	//      else 0

	//    bookkeeper.branches += additionalPaths

	cnt := v.Counter(b).Next()

	thenBranchComment := fmt.Sprintf("[then-branch: %d | %s | %s]", cnt, rt.Str(condition), brancherLiveOrDead(executeThenBranch))
	elseBranchComment := fmt.Sprintf("[else-branch: %d | %s | %s]", cnt, rt.Str(negatedCondition), brancherLiveOrDead(executeElseBranch))

	v.Decider().Prover().Comment(func() string { return thenBranchComment })
	v.Decider().Prover().Comment(func() string { return elseBranchComment })

	var elseBranchVerifier string

	uidBranchPoint := v.SymbExLog().InsertBranchPoint(2, rt.Some(condition), rt.Some(conditionExp.F1))
	var functionsOfCurrentDecider rt.Set[*FunctionDecl]
	var macrosOfCurrentDecider []*MacroDecl
	var proverConfigArgsOfCurrentDecider rt.Map[string, string]
	wasElseExecutedOnDifferentVerifier := false
	var functionsOfElseBranchDecider rt.Set[*FunctionDecl]
	var proverConfigArgsOfElseBranchDecider rt.Map[string, string]
	var macrosOfElseBranchDecider []*MacroDecl
	var pcsForElseBranch PathConditionStack
	noOfErrors := 0

	var elseBranchVerificationTask func(Verifier) VerificationResult
	if InfeasiblePath.ExploreBranch(executeElseBranch) {
		// [BRANCH-PARALLELISATION]
		// Compute the following sets
		//   1. only if the else-branch needs to be explored
		//   2. right now, i.e. not when the exploration actually takes place
		// The first requirement avoids computing the sets in cases where they are not
		// needed, the second one ensures that the current path conditions (etc.) of the
		// "offloading" verifier are captured.
		if parallelizeElseBranch {
			functionsOfCurrentDecider = v.Decider().FreshFunctions()
			macrosOfCurrentDecider = v.Decider().FreshMacros()
			proverConfigArgsOfCurrentDecider = v.Decider().GetProverOptions()
			pcsForElseBranch = v.Decider().Pcs().Duplicate()
			noOfErrors = v.ErrorsReportedSoFar().Get()
		}

		elseBranchVerificationTask = func(v0 Verifier) VerificationResult {
			v0.SymbExLog().SwitchToNextBranch(uidBranchPoint)
			v0.SymbExLog().MarkReachable(uidBranchPoint)
			if v.UniqueId() != v0.UniqueId() {
				// [BRANCH-PARALLELISATION]
				// executing the else branch on a different verifier, need to adapt the state
				wasElseExecutedOnDifferentVerifier = true

				newFunctions := functionsOfCurrentDecider.Diff(v0.Decider().FreshFunctions())
				v0FreshMacros := rt.SetOf(v0.Decider().FreshMacros()...)
				var newMacros []*MacroDecl
				for _, m := range macrosOfCurrentDecider {
					if !v0FreshMacros.Contains(m) {
						newMacros = append(newMacros, m)
					}
				}

				v0.Decider().Prover().Comment(func() string { return fmt.Sprintf("[Shifting execution from %s to %s]", v.UniqueId(), v0.UniqueId()) })
				proverConfigArgsOfElseBranchDecider = v0.Decider().GetProverOptions()
				v0.Decider().ResetProverOptions()
				v0.Decider().SetProverOptions(proverConfigArgsOfCurrentDecider)
				v0.Decider().Prover().Comment(func() string { return "Bulk-declaring functions" })
				v0.Decider().DeclareAndRecordAsFreshFunctions(newFunctions)
				v0.Decider().Prover().Comment(func() string { return "Bulk-declaring macros" })
				v0.Decider().DeclareAndRecordAsFreshMacros(newMacros)

				v0.Decider().Prover().Comment(func() string { return fmt.Sprintf("Taking path conditions from source verifier %s", v.UniqueId()) })
				v0.Decider().SetPcs(pcsForElseBranch)
				v0.ErrorsReportedSoFar().Set(noOfErrors)
			}
			elseBranchVerifier = v0.UniqueId()

			return ExecutionFlowController.Locally(s, v0, func(s1 *State, v1 Verifier) VerificationResult {
				v1.Decider().Prover().Comment(func() string { return fmt.Sprintf("[else-branch: %d | %s]", cnt, rt.Str(negatedCondition)) })
				v1.Decider().SetCurrentBranchCondition(negatedCondition, rt.T2[silver.Exp, rt.Option[silver.Exp]](negatedConditionExp, negatedConditionExpNew), analysisInfos1)
				if VerifierObj.Config().IsDependencyAnalysisEnabled() && !executeElseBranch {
					v.Decider().CheckSmoke(analysisInfos1.OverrideDependencyType2(silver.InternalObj).WithMergeInfo(silver.NewNoDependencyAnalysisMerge()), false)
				}

				var functionsOfElseBranchdDeciderBefore rt.Set[*FunctionDecl]
				nMacrosOfElseBranchDeciderBefore := 0

				if v.UniqueId() != v0.UniqueId() {
					v1.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterInhale())
					if s.UnderJoin() {
						nMacrosOfElseBranchDeciderBefore = len(v1.Decider().FreshMacros())
						functionsOfElseBranchdDeciderBefore = v1.Decider().FreshFunctions()
					}
				}

				result := fElse(v1.StateConsolidator(s1).ConsolidateOptionally(s1, v1), v1)
				if wasElseExecutedOnDifferentVerifier {
					v1.Decider().ResetProverOptions()
					v1.Decider().SetProverOptions(proverConfigArgsOfElseBranchDecider)
					if s.UnderJoin() {
						functionsOfElseBranchDecider = v1.Decider().FreshFunctions().Diff(functionsOfElseBranchdDeciderBefore)
						macrosOfElseBranchDecider = rt.Drop(v1.Decider().FreshMacros(), nMacrosOfElseBranchDeciderBefore)
					}
				}
				return result
			})
		}
	} else {
		elseBranchVerificationTask = func(Verifier) VerificationResult { return NewUnreachable() }
	}

	var elseBranchFuture concurrencyFuture[[]VerificationResult]
	if InfeasiblePath.ExploreBranch(executeElseBranch) {
		if parallelizeElseBranch {
			// [BRANCH-PARALLELISATION]
			elseBranchFuture = v.VerificationPoolManager().QueueVerificationTask(func(v0 WorkerVerifier) []VerificationResult {
				res := elseBranchVerificationTask(v0)

				return []VerificationResult{res}
			})
		} else {
			// The by-name argument is evaluated by the first Get, i.e. after the then-branch.
			elseBranchFuture = NewSynchronousFuture[[]VerificationResult](&concurrencyFunctionCallable[[]VerificationResult]{func() []VerificationResult {
				return []VerificationResult{elseBranchVerificationTask(v)}
			}})
		}
	} else {
		// CompletableFuture.completedFuture
		elseBranchFuture = NewSynchronousFuture[[]VerificationResult](&concurrencyFunctionCallable[[]VerificationResult]{func() []VerificationResult {
			return []VerificationResult{NewUnreachable()}
		}})
	}

	var thenRes VerificationResult
	if InfeasiblePath.ExploreBranch(executeThenBranch) {
		v.SymbExLog().MarkReachable(uidBranchPoint)
		thenRes = ExecutionFlowController.Locally(s, v, func(s1 *State, v1 Verifier) VerificationResult {
			v1.Decider().Prover().Comment(func() string { return fmt.Sprintf("[then-branch: %d | %s]", cnt, rt.Str(condition)) })
			v1.Decider().SetCurrentBranchCondition(condition, conditionExp, analysisInfos1)
			if VerifierObj.Config().IsDependencyAnalysisEnabled() && !executeThenBranch {
				v.Decider().CheckSmoke(analysisInfos1.OverrideDependencyType2(silver.InternalObj).WithMergeInfo(silver.NewNoDependencyAnalysisMerge()), false)
			}

			return fThen(v1.StateConsolidator(s1).ConsolidateOptionally(s1, v1), v1)
		})
	} else {
		thenRes = NewUnreachable()
	}
	if thenRes.IsFatal() && !thenRes.IsReported() && s.ParallelizeBranches() && s.IsLastRetry() {
		thenRes.SetIsReported(true)
		v.Reporter().Report(silver.NewBranchFailureMessage("silicon", s.CurrentMember().Get(),
			ReportingPkg.CondenseToViperResult([]VerificationResult{thenRes}).(*silver.Failure), false))
	}

	res := thenRes.Combine(func() VerificationResult {
		// [BRANCH-PARALLELISATION]
		var rs []VerificationResult
		rt.TryCatch(func() []VerificationResult {
			if parallelizeElseBranch {
				pcsAfterThenBranch := v.Decider().Pcs().Duplicate()
				noOfErrorsAfterThenBranch := v.ErrorsReportedSoFar().Get()

				pcsBefore := v.Decider().Pcs()

				rs = elseBranchFuture.Get()

				if !rt.Equal(v.Decider().Pcs(), pcsBefore) && v.UniqueId() != elseBranchVerifier {
					// we have done other work during the join, need to reset
					v.Decider().Prover().Comment(func() string { return "Resetting path conditions after interruption" })
					v.Decider().SetPcs(pcsAfterThenBranch)
					v.ErrorsReportedSoFar().Set(noOfErrorsAfterThenBranch)
					v.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterInhale())
					v.Decider().ResetProverOptions()
					v.Decider().SetProverOptions(proverConfigArgsOfCurrentDecider)
				}
			} else {
				rs = elseBranchFuture.Get()
			}
			return rs
		}, func(ex error) ([]VerificationResult, bool) {
			if ee, ok := ex.(*reportingExecutionException); ok {
				rt.PrintStackTrace(os.Stderr, ee.Cause)
			}
			return nil, false // throw ex
		}, nil)

		rt.Assert(len(rs) == 1, func() string {
			return fmt.Sprintf("Expected a single verification result but found %d", len(rs))
		})
		if rs[0].IsFatal() && !rs[0].IsReported() && s.ParallelizeBranches() && s.IsLastRetry() {
			rs[0].SetIsReported(true)
			v.Reporter().Report(silver.NewBranchFailureMessage("silicon", s.CurrentMember().Get(),
				ReportingPkg.CondenseToViperResult([]VerificationResult{rs[0]}).(*silver.Failure), false))
		}
		return rs[0]
	}, parallelizeElseBranch)
	v.SymbExLog().EndBranchPoint(uidBranchPoint)
	if wasElseExecutedOnDifferentVerifier && s.UnderJoin() {
		v.Decider().Prover().Comment(func() string { return "[To continue after join, adding else branch functions and macros to current verifier.]" })
		v.Decider().Prover().Comment(func() string { return "Bulk-declaring functions" })
		v.Decider().DeclareAndRecordAsFreshFunctions(functionsOfElseBranchDecider)
		v.Decider().Prover().Comment(func() string { return "Bulk-declaring macros" })
		v.Decider().DeclareAndRecordAsFreshMacros(macrosOfElseBranchDecider)
	}
	return res
}

// brancherLiveOrDead is the Scala `if (b) "live" else "dead"` of the branch comments.
func brancherLiveOrDead(b bool) string {
	if b {
		return "live"
	}
	return "dead"
}
