// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/SymbolicExecutionRules.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// SymbolicExecutionRules is the trait SymbolicExecutionRules.
type SymbolicExecutionRules interface {
	Is_SymbolicExecutionRules()
	DebugOn() bool
	RecordFailedAssertion(s *State, v Verifier, failedAssert Term, e rt.Option[silver.Exp], finalExp rt.Option[silver.Exp], analysisInfos AnalysisInfos)
	RecordFailedFalseAssertion(s *State, v Verifier, analysisInfos AnalysisInfos)
	CreateFailure(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertDescription string, generateNewModel bool) *Failure
	CreateFailure2(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertDescription string) *Failure
	CreateFailure3(ve silver.VerificationError, v Verifier, s *State, missingTermDescription string) *Failure
	CreateFailure4(ve silver.VerificationError, v Verifier, s *State, missingTermDescription string, generateNewModel bool) *Failure
	CreateFailure5(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertExp rt.Option[silver.Exp]) *Failure
	CreateFailure6(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, generateNewModel bool, failedAssertExp rt.Option[silver.Exp]) *Failure
	CreateFailure7(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertExp rt.Option[DebugExp], generateNewModel bool) *Failure
}

// SymbolicExecutionRulesBase holds the state and the concrete members of the trait SymbolicExecutionRules.
type SymbolicExecutionRulesBase struct {
	rt.SelfHolder
	debugOn rt.Lazy[bool]
}

// InitSymbolicExecutionRules initialises the trait base of SymbolicExecutionRules.
func (b *SymbolicExecutionRulesBase) InitSymbolicExecutionRules() {
 b.requireOrdinaryInheritedExecutor()
 if actual,k:=b.Self().(*MaskHeapSupporterT);k&&actual.sourceMask!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected maskHeapSupporter inherited native init held"})}
	b.debugOn = rt.Lazy[bool]{}
}

func (*SymbolicExecutionRulesBase) Is_SymbolicExecutionRules() {}

// DebugOn is the lazy val debugOn = Verifier.config.enableDebugging().
func (b *SymbolicExecutionRulesBase) DebugOn() bool { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	return b.debugOn.Get(func() bool { return VerifierObj.Config().EnableDebugging().Apply() })
}

/**
 * Records that `failedAssert` could not be proven. Only the final attempt (see [[State.isLastRetry]]) records the
 * failure: a failure in an earlier attempt may still be resolved by a subsequent retry and is thus not final.
 */
func (b *SymbolicExecutionRulesBase) RecordFailedAssertion(s *State, v Verifier, failedAssert Term, e rt.Option[silver.Exp], finalExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	if s.RetryLevel() == 0 {
		v.Decider().HandleFailedAssertion(failedAssert, e, finalExp, analysisInfos, v.ReportFurtherErrors())
	}
}

/** Records a failure for which no specific assertion is available, such as missing permissions, by using `false`. */
func (b *SymbolicExecutionRulesBase) RecordFailedFalseAssertion(s *State, v Verifier, analysisInfos AnalysisInfos) { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	falseExp := rt.None[silver.Exp]()
	if b.DebugOn() {
		falseExp = rt.Some[silver.Exp](silver.NewFalseLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	b.Self().(SymbolicExecutionRules).RecordFailedAssertion(s, v, FalseObj, falseExp, falseExp, analysisInfos)
}

func (b *SymbolicExecutionRulesBase) CreateFailure(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertDescription string, generateNewModel bool) *Failure { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
	if b.DebugOn() {
		debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4(failedAssertDescription))
	}
	return b.Self().(SymbolicExecutionRules).CreateFailure7(ve, v, s, failedAssert, debugExp, generateNewModel)
}

func (b *SymbolicExecutionRulesBase) CreateFailure2(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertDescription string) *Failure { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
	if b.DebugOn() {
		debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4(failedAssertDescription))
	}
	return b.Self().(SymbolicExecutionRules).CreateFailure7(ve, v, s, failedAssert, debugExp, false)
}

func (b *SymbolicExecutionRulesBase) CreateFailure3(ve silver.VerificationError, v Verifier, s *State, missingTermDescription string) *Failure { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	debugExp := rt.None[DebugExp]()
	if b.DebugOn() {
		debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4(
			"Asserted term for '" + missingTermDescription + "' not available, substituting false."))
	}
	return b.Self().(SymbolicExecutionRules).CreateFailure7(ve, v, s, FalseObj, debugExp, false)
}

func (b *SymbolicExecutionRulesBase) CreateFailure4(ve silver.VerificationError, v Verifier, s *State, missingTermDescription string, generateNewModel bool) *Failure { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	debugExp := rt.None[DebugExp]()
	if b.DebugOn() {
		debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4(
			"Asserted term for '" + missingTermDescription + "' not available, substituting false."))
	}
	return b.Self().(SymbolicExecutionRules).CreateFailure7(ve, v, s, FalseObj, debugExp, generateNewModel)
}

func (b *SymbolicExecutionRulesBase) CreateFailure5(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertExp rt.Option[silver.Exp]) *Failure { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	debugExp := rt.None[DebugExp]()
	if b.DebugOn() {
		debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance8(failedAssertExp, failedAssertExp))
	}
	return b.Self().(SymbolicExecutionRules).CreateFailure7(ve, v, s, failedAssert, debugExp, false)
}

func (b *SymbolicExecutionRulesBase) CreateFailure6(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, generateNewModel bool, failedAssertExp rt.Option[silver.Exp]) *Failure { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	debugExp := rt.None[DebugExp]()
	if b.DebugOn() {
		debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance8(failedAssertExp, failedAssertExp))
	}
	return b.Self().(SymbolicExecutionRules).CreateFailure7(ve, v, s, failedAssert, debugExp, generateNewModel)
}

func (b *SymbolicExecutionRulesBase) CreateFailure7(ve silver.VerificationError, v Verifier, s *State, failedAssert Term, failedAssertExp rt.Option[DebugExp], generateNewModel bool) *Failure { b.requireOrdinaryInheritedExecutor();if actual,k:=b.Self().(*MaskHeapSupporterT);k{actual.requireOrdinarySourceMask()};
	if s.RetryLevel() == 0 && !ve.IsExpected() {
		if VerifierObj.Config().GenerateBlockMessages().Apply() {
			if memberOpt := s.CurrentMember(); memberOpt.IsDefined() {
				member := memberOpt.Get().(silver.Member)
				memberName := member.Name()
				if blockOpt := s.CurrentBlock(); blockOpt.IsDefined() {
					block := blockOpt.Get()
					v.Reporter().Report(silver.NewBlockFailureMessage(memberName, block.F1, block.F2))
				}
			}
		}

		v.ErrorsReportedSoFar().IncrementAndGet()
	}

	var ceTrafo rt.Option[silver.CounterexampleTransformer] = rt.None[silver.CounterexampleTransformer]()
	res := ve
	if wrapper, ok := ve.(*silver.ErrorWrapperWithExampleTransformer); ok {
		ceTrafo = rt.Some[silver.CounterexampleTransformer](wrapper.Transformer())
		res = wrapper.WrappedError()
	}
	if v != nil && (VerifierObj.Config().ReportReasonUnknown().Apply() || VerifierObj.Config().Counterexample().ToOption().IsDefined()) {
		if generateNewModel || !v.Decider().HasModel() {
			v.Decider().GenerateModel()
		}
	}
	var counterexample rt.Option[silver.Counterexample] = rt.None[silver.Counterexample]()
	if v != nil && VerifierObj.Config().Counterexample().ToOption().IsDefined() {
		if v.Decider().IsModelValid() {
			nativeModel := v.Decider().GetModel()
			ceType := VerifierObj.Config().Counterexample().Apply()
			var ce silver.Counterexample
			switch ceType.(type) {
			case *silver.NativeModelT:
				oldHeaps := s.OldHeaps().MapValues(func(heap Heap) []Chunk { return heap.Values() })
				ce = NewSiliconNativeCounterexample(s.G(), s.H().Values(), oldHeaps, nativeModel)
			case *silver.VariablesModelT:
				ce = NewSiliconVariableCounterexample(s.G(), nativeModel)
			case *silver.MappedModelT:
				ce = NewSiliconMappedCounterexample(s.G(), s.H().Values(), s.OldHeaps(), nativeModel, s.Program())
			case *silver.RawModelT:
				ce = NewSiliconRawCounterexample(nativeModel, s.G(), s.H().Values(), s.OldHeaps(), s.Program())
			case *silver.ResolvedModelT:
				ce = NewSiliconResolvedCounterexample(nativeModel, s.G(), s.H().Values(), s.OldHeaps(), s.Program())
			default:
				panic(rt.NewMatchError(ceType))
			}
			var finalCE silver.Counterexample = ce
			if trafo, ok := ceTrafo.Unpack(); ok {
				finalCE = trafo.F()(ce)
			}
			counterexample = rt.Some(finalCE)
		}
	}

	reasonUnknown := rt.None[string]()
	if v != nil && VerifierObj.Config().ReportReasonUnknown().Apply() {
		// Some(null) if the prover gave no reason; the option is only ever printed, and null prints as "null".
		reason := "null"
		if r := v.Decider().Prover().GetReasonUnknown(); r != nil {
			reason = *r
		}
		reasonUnknown = rt.Some(reason)
	}

	branchconditions := []silver.Exp{}
	if VerifierObj.Config().EnableBranchconditionReporting().Apply() {
		for _, bce := range v.Decider().Pcs().BranchConditionExps() {
			e := bce.F1
			/* remove "true" bcs introduced by viper.silicon.utils.ast.BigAnd */
			if _, isTrueLit := e.(*silver.TrueLit); !isTrueLit {
				branchconditions = rt.Append(branchconditions, e)
			}
		}
	}

	if VerifierObj.Config().EnableDebugging().Apply() {
		assumptions := v.Decider().Pcs().AssumptionExps()
		bcExps := rt.Map1(v.Decider().Pcs().BranchConditionExps(), func(bce rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) rt.Tuple2[silver.Exp, silver.Exp] {
			return rt.T2[silver.Exp, silver.Exp](bce.F1, bce.F2.Get())
		})
		res.SetFailureContexts([]silver.FailureContext{
			NewSiliconDebuggingFailureContext(v.Decider().Pcs().BranchConditions(), bcExps,
				counterexample, reasonUnknown, rt.Some(s), rt.Some(v), v.Decider().Prover().GetAllEmits(), v.Decider().Prover().PreambleAssumptions(),
				v.Decider().MacroDecls(), v.Decider().FunctionDecls(), assumptions, failedAssert, failedAssertExp.Get()),
		})
	} else {
		res.SetFailureContexts([]silver.FailureContext{
			NewSiliconFailureContext(branchconditions, counterexample, reasonUnknown),
		})
	}

	return NewFailure(res, v.ReportFurtherErrors())
}

// Inherited native operations must latch the same actual Executor owner
// before any lazy or failure operation, including prior native access.
func(b *SymbolicExecutionRulesBase)requireOrdinaryInheritedExecutor(){
 if x,k:=b.Self().(*DefaultStateConsolidator);k{x.requireOrdinaryDefaultConsolidator()}
 if x,k:=b.Self().(*MinimalStateConsolidator);k{x.requireOrdinaryMinimalConsolidator()}
 if x,k:=b.Self().(*ConsumerT);k{x.requireOrdinarySourceConsumer()}
 if x,k:=b.Self().(*ProducerT);k{x.requireOrdinarySourceProducer()}
 if x,k:=b.Self().(*EvaluatorT);k{x.requireOrdinarySourceEvaluator()}
 if x,k:=b.Self().(*InfeasiblePathT);k{x.requireOrdinarySourceInfeasible()}
 if x,k:=b.Self().(*ExecutorT);k{
  if x.sourceExecutor!=nil&&b!=&x.SymbolicExecutionRulesBase{panic(silver.SourceAnnotationInfoUnavailable{Stage:"copied selected Executor symbolic base held"})}
  x.requireOrdinarySourceExecutor()
 }
}
