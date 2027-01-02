// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/ExecutionFlowController.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ExecutionFlowRules interface {
	SymbolicExecutionRules
	Is_ExecutionFlowRules()
	// LocallyWithResult is the erased form of the generic member locallyWithResult[R].
	LocallyWithResult(s *State, v Verifier,
		block func(*State, Verifier, func(any) VerificationResult) VerificationResult,
		Q func(any) VerificationResult) VerificationResult
	Locally(s *State, v Verifier, block func(*State, Verifier) VerificationResult) VerificationResult
	TryOrFail0(s *State, v Verifier,
		action func(*State, Verifier, func(*State, Verifier) VerificationResult) VerificationResult,
		Q func(*State, Verifier) VerificationResult) VerificationResult
	// TryOrFail1 is the erased form of tryOrFail1[R1].
	TryOrFail1(s *State, v Verifier,
		action func(*State, Verifier, func(*State, any, Verifier) VerificationResult) VerificationResult,
		Q func(*State, any, Verifier) VerificationResult) VerificationResult
	// TryOrFail2 is the erased form of tryOrFail2[R1, R2].
	TryOrFail2(s *State, v Verifier,
		action func(*State, Verifier, func(*State, any, any, Verifier) VerificationResult) VerificationResult,
		Q func(*State, any, any, Verifier) VerificationResult) VerificationResult
}

type ExecutionFlowControllerT struct {
	SymbolicExecutionRulesBase
}

var ExecutionFlowController = newExecutionFlowControllerT()

func newExecutionFlowControllerT() *ExecutionFlowControllerT {
	x := &ExecutionFlowControllerT{}
	x.InitSelf(x)
	return x
}

func (*ExecutionFlowControllerT) Is_ExecutionFlowRules() {}

func (*ExecutionFlowControllerT) LocallyWithResult(s *State, v Verifier,
	block func(*State, Verifier, func(any) VerificationResult) VerificationResult,
	Q func(any) VerificationResult) VerificationResult {
	return executionFlowLocallyWithResult[any](s, v, block, Q)
}

// executionFlowLocallyWithResult is the generic body of locallyWithResult[R].
// Go methods cannot have type parameters, hence the package-level function.
func executionFlowLocallyWithResult[R any](s *State, v Verifier,
	block func(*State, Verifier, func(R) VerificationResult) VerificationResult,
	Q func(R) VerificationResult) VerificationResult {

	var optBlockData rt.Option[R]

	v.Decider().PushScope()

	blockResult := block(s, v, func(blockData R) VerificationResult {
		rt.Assert(optBlockData.IsEmpty(), func() string {
			return "Unexpectedly found more than one block data result. Note that the local " +
				"block is not expected to branch (non-locally)"
		})

		optBlockData = rt.Some(blockData)

		return NewSuccess()
	})

	v.Decider().PopScope()

	switch blockResult.(type) {
	case FatalResult:
		// If the local block yielded a fatal result, then the continuation Q
		// will not be invoked. That is, the current execution path will be
		// terminated.
		return blockResult

	case NonFatalResult:
		// If the local block yielded a non-fatal result, then the continuation
		// will only be invoked if the execution of the block yielded data
		// that the continuation Q can be invoked with, i.e. a result of type D.
		// If the block's execution did not yield such a result, then the
		// current execution path will be terminated.
		if optBlockData.IsDefined() {
			localData := optBlockData.Get()
			return blockResult.AndAnd(func() VerificationResult { return Q(localData) })
		}
		return blockResult

	default:
		panic(rt.NewMatchError(blockResult))
	}
}

func (*ExecutionFlowControllerT) Locally(s *State, v Verifier, block func(*State, Verifier) VerificationResult) VerificationResult {
	return executionFlowLocallyWithResult[VerificationResult](s, v,
		func(s1 *State, v1 Verifier, QL func(VerificationResult) VerificationResult) VerificationResult {
			return QL(block(s1, v1))
		},
		func(x VerificationResult) VerificationResult { return x })
}

// executionFlowTryOrFailWithResult is the generic body of the private tryOrFailWithResult[R].
func executionFlowTryOrFailWithResult[R any](s *State, v Verifier,
	action func(*State, Verifier, func(*State, R, Verifier) VerificationResult) VerificationResult,
	Q func(*State, R, Verifier) VerificationResult) VerificationResult {

	localActionSuccess := false
	beforeTryMark := v.Decider().Pcs().Mark()

	// TODO: Consider how to handle situations where the action branches and the first branch
	//       succeeds, i.e. localActionSuccess has been set to true, but the second fails.
	//       Currently, the verification will fail without attempting to remedy the situation,
	//       e.g. by performing a state consolidation.
	firstActionResult := action(
		s.Copy(func(c *StateFields) { c.retryLevel = s.retryLevel + 1 }),
		v,
		func(s1 *State, r R, v1 Verifier) VerificationResult {
			localActionSuccess = true
			return Q(s1.Copy(func(c *StateFields) { c.retryLevel = s.retryLevel }), r, v1)
		})

	var finalActionResult VerificationResult
	if localActionSuccess || !firstActionResult.IsFatal() {
		// Action succeeded locally, or yielded non-fatal result (e.g. because the
		// current branch turned out to be infeasible)
		finalActionResult = firstActionResult
	} else {
		v.Decider().Pcs().PopUntilMark(beforeTryMark)
		s0 := v.StateConsolidator(s).Consolidate(s, v)

		comLog := NewCommentRecord(rt.Some("Retry"), s0, v.Decider().Pcs())
		sepIdentifier := v.SymbExLog().OpenScope(comLog)

		temporaryMCE := executionFlowExhaleModeIsMoreComplete(
			s0.CurrentMember().FlatMap(func(m silver.Member) rt.Option[ExhaleMode] {
				return AnnotationSupporter.GetExhaleMode(m, v.Reporter())
			}),
			func() ExhaleMode { return VerifierObj.Config().ExhaleMode() })
		temporaryMCEQP := executionFlowExhaleModeIsMoreComplete(
			s0.CurrentMember().FlatMap(func(m silver.Member) rt.Option[ExhaleMode] {
				return AnnotationSupporter.GetExhaleModeQP(m, v.Reporter())
			}),
			func() ExhaleMode { return VerifierObj.Config().ExhaleModeQP() })

		finalActionResult = action(
			s0.Copy(func(c *StateFields) {
				c.retrying = true
				c.retryLevel = s.retryLevel
				c.moreCompleteExhale = temporaryMCE
				c.moreCompleteExhaleQP = temporaryMCEQP
			}),
			v,
			func(s1 *State, r R, v1 Verifier) VerificationResult {
				v1.SymbExLog().CloseScope(sepIdentifier)
				return Q(s1.Copy(func(c *StateFields) {
					c.retrying = false
					c.moreCompleteExhale = s0.moreCompleteExhale
					c.moreCompleteExhaleQP = s0.moreCompleteExhaleQP
				}), r, v1)
			})
	}

	return finalActionResult
}

// executionFlowExhaleModeIsMoreComplete is the match in the Scala body of
// tryOrFailWithResult: Greedy gives false, MoreComplete and MoreCompleteOnDemand
// give true, and otherwise the configured mode (not Greedy) is used.
func executionFlowExhaleModeIsMoreComplete(annotated rt.Option[ExhaleMode], configured func() ExhaleMode) bool {
	if annotated.IsDefined() {
		switch annotated.Get().(type) {
		case *GreedyT:
			return false
		case *MoreCompleteT, *MoreCompleteOnDemandT:
			return true
		}
	}
	return !rt.Equal(configured(), Greedy)
}

func (*ExecutionFlowControllerT) TryOrFail0(s *State, v Verifier,
	action func(*State, Verifier, func(*State, Verifier) VerificationResult) VerificationResult,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	return executionFlowTryOrFailWithResult[any](s, v,
		func(s1 *State, v1 Verifier, QS func(*State, any, Verifier) VerificationResult) VerificationResult {
			return action(s1, v1, func(s2 *State, v2 Verifier) VerificationResult { return QS(s2, nil, v2) })
		},
		func(s2 *State, _ any, v2 Verifier) VerificationResult { return Q(s2, v2) })
}

func (*ExecutionFlowControllerT) TryOrFail1(s *State, v Verifier,
	action func(*State, Verifier, func(*State, any, Verifier) VerificationResult) VerificationResult,
	Q func(*State, any, Verifier) VerificationResult) VerificationResult {

	return executionFlowTryOrFailWithResult[any](s, v, action, Q)
}

func (*ExecutionFlowControllerT) TryOrFail2(s *State, v Verifier,
	action func(*State, Verifier, func(*State, any, any, Verifier) VerificationResult) VerificationResult,
	Q func(*State, any, any, Verifier) VerificationResult) VerificationResult {

	return executionFlowTryOrFailWithResult[rt.Tuple2[any, any]](s, v,
		func(s1 *State, v1 Verifier, QS func(*State, rt.Tuple2[any, any], Verifier) VerificationResult) VerificationResult {
			return action(s1, v1, func(s2 *State, r21 any, r22 any, v2 Verifier) VerificationResult {
				return QS(s2, rt.T2[any, any](r21, r22), v2)
			})
		},
		func(s2 *State, r rt.Tuple2[any, any], v2 Verifier) VerificationResult {
			return Q(s2, r.F1, r.F2, v2)
		})
}
