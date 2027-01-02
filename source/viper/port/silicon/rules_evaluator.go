// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/Evaluator.scala

package silicon

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/* TODO: With the current design w.r.t. parallelism, eval should never "move" an execution
 *       to a different verifier. Hence, consider not passing the verifier to continuations
 *       of eval.
 */

type EvaluationRules interface {
	SymbolicExecutionRules
	Is_EvaluationRules()

	Evals(s *State, es []silver.Exp, pvef func(silver.Exp) silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
		Q func(*State, []Term, rt.Option[[]silver.Exp], Verifier) VerificationResult) VerificationResult

	Eval(s *State, e silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
		Q func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult

	EvalQuantified(s *State,
		quant Quantifier,
		vars []*silver.LocalVarDecl,
		es1 []silver.Exp,
		es2 []silver.Exp,
		optTriggers rt.Option[[]*silver.Trigger],
		name string,
		pve silver.PartialVerificationError,
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, []*Var, rt.Option[[]*silver.LocalVarDecl], []Term, rt.Option[[]silver.Exp],
			rt.Option[rt.Tuple5[[]Term, rt.Option[[]silver.Exp], []*Trigger, rt.Tuple2[[]Term, []*Quantification], rt.Option[rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]]]],
			Verifier) VerificationResult) VerificationResult
}

// EvaluatorT is the object evaluator.
type EvaluatorT struct {
	SymbolicExecutionRulesBase
 sourceEvaluator *sourceEvaluatorModuleOwner
 sourceNativeEvaluator bool
}

var Evaluator = newEvaluator()

func newEvaluator() *EvaluatorT {
	ev := &EvaluatorT{}
	ev.InitSelf(ev)
	return ev
}

func (*EvaluatorT) Is_EvaluationRules() {}

func (ev *EvaluatorT) Evals(s *State, es []silver.Exp, pvef func(silver.Exp) silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, []Term, rt.Option[[]silver.Exp], Verifier) VerificationResult) VerificationResult { ev.requireOrdinarySourceEvaluator();

	return ev.evals2(s, es, []Term{}, pvef, v, analysisInfos, Q)
}

func (ev *EvaluatorT) evals2(s *State, es []silver.Exp, ts []Term, pvef func(silver.Exp) silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, []Term, rt.Option[[]silver.Exp], Verifier) VerificationResult) VerificationResult {

	if len(es) == 0 {
		return Q(s, rt.Reverse(ts), OptionWhenDeciderDecider(ev.DebugOn(), func() []silver.Exp { return []silver.Exp{} }), v)
	}
	return ev.Eval(s, es[0], pvef(es[0]), v, analysisInfos, func(s1 *State, t Term, eNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
		return ev.evals2(s1, es[1:], rt.Prepend(t, ts), pvef, v1, analysisInfos, func(s2 *State, ts2 []Term, es2 rt.Option[[]silver.Exp], v2 Verifier) VerificationResult {
			return Q(s2, ts2, eNew.Map(func(eN silver.Exp) []silver.Exp { return rt.Prepend(eN, es2.Get()) }), v2)
		})
	})
}

/** Wrapper Method for eval, for logging. See Executor.scala for explanation of analogue. **/
func (ev *EvaluatorT) Eval(s *State, e silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult { ev.requireOrdinarySourceEvaluator();

	sepIdentifier := v.SymbExLog().OpenScope(NewEvaluateRecord(e, s, v.Decider().Pcs()))
	analysisInfos1 := v.Decider().AnalysisHooks().EnterNode(analysisInfos, e.Info(), e)

	return ev.Eval3(s, e, pve, v, analysisInfos1, func(s1 *State, t Term, eNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
		v1.SymbExLog().CloseScope(sepIdentifier)
		return Q(s1, t, eNew, v1)
	})
}

func (ev *EvaluatorT) Eval3(s *State, e silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult { ev.requireOrdinarySourceEvaluator();

	/* For debugging only */
	switch e.(type) {
	case *silver.TrueLit, *silver.FalseLit, *silver.NullLit, *silver.IntLit, *silver.FullPerm, *silver.NoPerm,
		silver.AbstractLocalVar, *silver.WildcardPerm, *silver.FractionalPerm, *silver.Result,
		*silver.FieldAccess:

	default:
		v.Logger().Debug(fmt.Sprintf("\nEVAL %s: %s", SourceLineColumn(e), rt.Str(e)))
		v.Logger().Debug(v.StateFormatter().Format(s, v.Decider().Pcs()))
		if s.PartiallyConsumedHeap().NonEmpty() {
			v.Logger().Debug("pcH = " + rt.MkString(rt.Map1(s.PartiallyConsumedHeap().ToSeq(), v.StateFormatter().Format3), "", ",\n     ", ""))
		}
		if len(s.ReserveHeaps()) > 0 {
			v.Logger().Debug("hR = " + rt.MkString(rt.Map1(s.ReserveHeaps(), v.StateFormatter().Format3), "", ",\n     ", ""))
		}
		if hLhs, ok := s.OldHeaps().Get(VerifierObj.MAGIC_WAND_LHS_STATE_LABEL()).Unpack(); ok {
			v.Logger().Debug("hLhs = " + v.StateFormatter().Format3(hLhs))
		}
		v.Decider().Prover().Comment(func() string { return fmt.Sprintf("[eval] %s", rt.Str(e)) })
	}

	/* Switch to the eval heap (σUsed) of magic wand's exhale-ext, if necessary.
	 * Also deactivate magic wand's recording of consumed and produced permissions: if the
	 * evaluation to perform involves consuming or producing permissions, e.g. because of
	 * an unfolding expression, these should not be recorded.
	 */
	s1 := s.Copy(func(c *StateFields) {
		c.h = MagicWandSupporter.GetEvalHeap(s, v)
		c.reserveHeaps = []Heap{}
		c.exhaleExt = false
	})

	return ev.Eval2(s1, e, pve, v, analysisInfos, func(s2 *State, t Term, eNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
		s3 := s2
		if s2.RecordPossibleTriggers() {
			if pt, ok := e.(silver.PossibleTrigger); ok {
				s3 = s2.Copy(func(c *StateFields) { c.possibleTriggers = s2.PossibleTriggers().Updated(pt, t) })
			} else if fa, ok := e.(*silver.FieldAccess); ok && v.HeapSupporter().IsPossibleTrigger(s2, fa) {
				s3 = s2.Copy(func(c *StateFields) { c.possibleTriggers = s2.PossibleTriggers().Updated(fa, t) })
			}
		}
		s4 := s3.Copy(func(c *StateFields) {
			c.h = s.H()
			c.reserveHeaps = s.ReserveHeaps()
			c.exhaleExt = s.ExhaleExt()
		})
		return Q(s4, t, eNew, v1)
	})
}

func (ev *EvaluatorT) Eval2(s *State, e silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult { ev.requireOrdinarySourceEvaluator();

	debugOn := ev.DebugOn()
	eOpt := optionWhenExp(debugOn, func() silver.Exp { return e })

	switch e := e.(type) {
	case *silver.TrueLit:
		return Q(s, TrueObj, eOpt, v)
	case *silver.FalseLit:
		return Q(s, FalseObj, eOpt, v)

	case *silver.NullLit:
		return Q(s, NullObj, eOpt, v)
	case *silver.IntLit:
		return Q(s, IntLiteralObj.Apply(e.I()), eOpt, v)

	case *silver.EqCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp2(s, e0, e1, EqualsObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, optionWhenExp(debugOn, func() silver.Exp {
				return silver.NewEqCmp(e0New.Get(), e1New.Get(), e.Pos(), e.Info(), e.ErrT())
			}), v1)
		})
	case *silver.NeCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp2(s, e0, e1, func(p0 Term, p1 Term) Term { return NotObj.Apply(EqualsObj.Apply(p0, p1)) }, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, optionWhenExp(debugOn, func() silver.Exp {
				return silver.NewNeCmp(e0New.Get(), e1New.Get(), e.Pos(), e.Info(), e.ErrT())
			}), v1)
		})

	case *silver.LocalVarWithVersion:
		sort := v.SymbolConverter().ToSort(e.Typ())
		term := VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply(e.Name()+"@"+v.UniqueId()), sort, false))
		return Q(s, term, eOpt, v)

	case silver.AbstractLocalVar:
		return Q(s, s.G().Apply(e), s.G().GetExp(e), v)

	case *silver.FullPerm:
		return Q(s, FullPerm, eOpt, v)
	case *silver.NoPerm:
		return Q(s, NoPerm, eOpt, v)

	case *silver.FractionalPerm:
		e0, e1 := e.Left(), e.Right()
		var t1 Term
		return ev.evalBinOp2(s, e0, e1, func(t0 Term, t1_ Term) Term {
			t1 = t1_
			return FractionPermObj.Apply(rt.T2(t0, t1))
		}, pve, v, analysisInfos, func(s1 *State, tFP Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return ev.failIfDivByZero(s1, tFP, e1, e1New, t1, Predef.Zero(), pve, v1, analysisInfos, func(s2 *State, t Term, v2 Verifier) VerificationResult {
				return Q(s2, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewFractionalPerm(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
				}), v2)
			})
		})

	case *silver.WildcardPerm:
		if s.AssertReadAccessOnly() {
			// We are in a context where permission amounts do not matter, so we can safely translate a wildcard to
			// a full permission.
			return Q(s, FullPerm, eOpt, v)
		}

		arp := v.Decider().FreshARP("$k")
		tVar, tConstraints, eVar := arp.F1, arp.F2, arp.F3
		constraintExp := OptionWhenDeciderDecider(debugOn, func() DebugExp {
			return DebugExpObj.CreateInstance5(fmt.Sprintf("%s > none", rt.Str(eVar.Get())), true)
		})
		v.Decider().AssumeDefinition2(tConstraints, constraintExp, analysisInfos)
		/* TODO: Only record wildcards in State.constrainableARPs that are used in exhale
		 *       position. Currently, wildcards used in inhale position (only) may not be removed
		 *       from State.constrainableARPs (potentially inefficient, but should be sound).
		 *
		 *       Probably better in general: change evaluator signature such that, in addition to
		 *       the resulting term, further data about the evaluation process (e.g. a mapping
		 *       from expressions to terms, fresh wildcards, ...) is returned.
		 *
		 *       Alternative (for just wildcards): introduce WildcardPerm, extract them from the
		 *       term returned by eval, mark as constrainable on client-side (e.g. in consumer).
		 */
		s1 := s.Copy(func(c *StateFields) {
			c.functionRecorder = s.FunctionRecorder().RecordConstrainedVar(tVar, tConstraints)
		}).SetConstrainable([]*Var{tVar}, true)
		return Q(s1, tVar, rt.UpOption[silver.Exp](eVar), v)

	case *silver.FieldAccess:
		return ev.Eval(s, e.Rcv(), pve, v, analysisInfos, func(s1 *State, tRcvr Term, eRcvr rt.Option[silver.Exp], v1 Verifier) VerificationResult {

			ve := pve.DueTo(silver.NewInsufficientPermission(e))
			return v.HeapSupporter().EvalFieldAccess(s1, e, tRcvr, eRcvr, ve, v1, analysisInfos, func(s2 *State, snap Term, v2 Verifier) VerificationResult {
				s2a := s2
				if debugOn && s.IsRecordingHeaps() {
					s2a = v2.RecordIntermediateHeap2(s2, NewEvalExp(e))
				}
				newFa := optionWhenExp(debugOn, func() silver.Exp {
					debugLabel := v2.GetDebugOldLabel(s2a, e.Pos(), rt.None[Heap]())
					if s1.IsEvalInOld() {
						return silver.NewFieldAccess(eRcvr.Get(), e.Field(), e.Pos(), e.Info(), e.ErrT())
					}
					return silver.NewDebugLabelledOld(
						silver.NewFieldAccess(eRcvr.Get(), e.Field(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
						debugLabel, e.Pos(), e.Info(), e.ErrT())
				})
				return Q(s2a, snap, newFa, v2)
			})
		})

	case *silver.Not:
		return ev.Eval(s, e.Exp(), pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, NotObj.Apply(t0), e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewNot(e0p, e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.Minus:
		return ev.Eval(s, e.Exp(), pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, MinusObj.Apply(rt.T2[Term, Term](IntLiteralObj.Apply(big.NewInt(0)), t0)), e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewMinus(e0p, e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.Old:
		return ev.evalInOldState(s, VerifierObj.PRE_STATE_LABEL(), e.Exp(), pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t0, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewOld(e0p, e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.DebugLabelledOld:
		e0, lbl := e.Exp(), e.OldLabel()
		heapName := lbl
		if i := strings.Index(lbl, "#"); i >= 0 {
			heapName = lbl[:i]
		}
		if s.OldHeaps().Get(heapName).IsEmpty() {
			failure := ev.CreateFailure3(pve.DueTo(silver.NewLabelledStateNotReached(silver.NewLabelledOld(e0, heapName, e.Pos(), e.Info(), e.ErrT()))),
				v, s, "labelled state reached")
			ev.RecordFailedFalseAssertion(s, v, analysisInfos)
			freshVar := v.Decider().Fresh3(v.SymbolConverter().ToSort(e.Typ()), rt.None[silver.PType]())
			if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
				return failure.Combine(func() VerificationResult { return Q(s, freshVar, rt.None[silver.Exp](), v) }, false)
			}
			return failure
		}
		return ev.evalInOldState(s, heapName, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, _ rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t0, rt.Some[silver.Exp](e), v1)
		})

	case *silver.LabelledOld:
		e0, lbl := e.Exp(), e.OldLabel()
		if s.OldHeaps().Get(lbl).IsEmpty() {
			failure := ev.CreateFailure3(pve.DueTo(silver.NewLabelledStateNotReached(e)), v, s, "labelled state reached")
			ev.RecordFailedFalseAssertion(s, v, analysisInfos)
			freshVar := v.Decider().Fresh3(v.SymbolConverter().ToSort(e.Typ()), rt.None[silver.PType]())
			if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
				return failure.Combine(func() VerificationResult { return Q(s, freshVar, rt.None[silver.Exp](), v) }, false)
			}
			return failure
		}
		return ev.evalInOldState(s, lbl, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t0, e0New.Map(func(e0p silver.Exp) silver.Exp {
				return silver.NewLabelledOld(e0p, lbl, e.Pos(), e.Info(), e.ErrT())
			}), v1)
		})

	case *silver.Let:
		x, e0, e1 := e.Variable(), e.Exp(), e.Body()
		return ev.Eval(s, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			t := v1.Decider().AppliedFresh("letvar", v1.SymbolConverter().ToSort(x.Typ()),
				rt.Map1(s1.RelevantQuantifiedVariables3(), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return p.F1 }))
			debugExp := OptionWhenDeciderDecider(debugOn, func() DebugExp {
				return DebugExpObj.CreateInstance3("letvar assignment", InsertionOrderedSetObj_Apply2(DebugExpObj.CreateInstance7(
					silver.NewEqCmp(x.LocalVar(), e0, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
					silver.NewEqCmp(x.LocalVar(), e0New.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))))
			})
			v1.Decider().AssumeDefinition2(BuiltinEqualsObj.Apply(rt.T2[Term, Term](t, t0)), debugExp, analysisInfos)
			newFuncRec := s1.FunctionRecorder().RecordFreshSnapshot(t.Applicable().(Function)).EnterLet(e)
			possibleTriggersBefore := rt.EmptyMap[silver.Exp, Term]()
			if s1.RecordPossibleTriggers() {
				possibleTriggersBefore = s1.PossibleTriggers()
			}
			return ev.Eval(s1.Copy(func(c *StateFields) {
				c.g = s1.G().Plus(rt.T2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]](x.LocalVar(), rt.T2(t0, e0New)))
				c.functionRecorder = newFuncRec
			}), e1, pve, v1, analysisInfos, func(s2 *State, t2 Term, e1New rt.Option[silver.Exp], v2 Verifier) VerificationResult {
				newPossibleTriggers := s2.PossibleTriggers()
				if s2.RecordPossibleTriggers() {
					addedTriggers := s2.PossibleTriggers().RemovedAll(possibleTriggersBefore.Keys())
					addedTriggersReplaced := rt.MapOf(rt.Map1(addedTriggers.Entries(), func(at rt.Tuple2[silver.Exp, Term]) rt.Tuple2[silver.Exp, Term] {
						return rt.T2(rt.As[silver.Exp](at.F1.Replace(x.LocalVar(), e0)), at.F2)
					})...)
					newPossibleTriggers = s2.PossibleTriggers().PlusPlus(addedTriggersReplaced)
				}
				s3 := s2.Copy(func(c *StateFields) {
					c.possibleTriggers = newPossibleTriggers
					c.functionRecorder = s2.FunctionRecorder().LeaveLet(e)
				})
				return Q(s3, t2, e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewLet(x, e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
				}), v2)
			})
		})

	case *silver.And:
		/* Strict evaluation of AND */
		if VerifierObj.Config().DisableShortCircuitingEvaluations().Apply() {
			e0, e1 := e.Left(), e.Right()
			return ev.evalBinOp2(s, e0, e1, func(t1 Term, t2 Term) Term { return AndObj.Apply(t1, t2) }, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewAnd(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
			})
		}

		/* Short-circuiting evaluation of AND */
		flattened := Ast.FlattenOperator(e, func(x silver.Exp) ([]silver.Exp, bool) {
			if and, ok := x.(*silver.And); ok {
				return []silver.Exp{and.Left(), and.Right()}, true
			}
			return nil, false
		})
		return ev.evalSeqShortCircuit(AndObj, s, flattened, pve, v, analysisInfos, Q)

	case *silver.Or:
		/* Strict evaluation of OR */
		if VerifierObj.Config().DisableShortCircuitingEvaluations().Apply() {
			e0, e1 := e.Left(), e.Right()
			return ev.evalBinOp2(s, e0, e1, func(t1 Term, t2 Term) Term { return OrObj.Apply(t1, t2) }, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewOr(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
			})
		}

		/* Short-circuiting evaluation of OR */
		flattened := Ast.FlattenOperator(e, func(x silver.Exp) ([]silver.Exp, bool) {
			if or, ok := x.(*silver.Or); ok {
				return []silver.Exp{or.Left(), or.Right()}, true
			}
			return nil, false
		})
		return ev.evalSeqShortCircuit(OrObj, s, flattened, pve, v, analysisInfos, Q)

	case *silver.Implies:
		e0, e1 := e.Left(), e.Right()
		impliesRecord := NewImpliesRecord(e, s, v.Decider().Pcs(), rt.Some("Implies"))
		uidImplies := v.SymbExLog().OpenScope(impliesRecord)
		return ev.Eval(s, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return ev.evalImplies(s1, t0, rt.T2(e0, e0New), e1, rt.Equal(e.Info(), FromShortCircuitingAnd), pve, v1, analysisInfos, func(s2 *State, t1 Term, e1New rt.Option[silver.Exp], v2 Verifier) VerificationResult {
				v2.SymbExLog().CloseScope(uidImplies)
				implExpP := e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewImplies(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) })
				return Q(s2, t1, implExpP, v2)
			})
		})

	case *silver.CondExp:
		e0, e1, e2 := e.Cond(), e.Thn(), e.Els()
		condExpRecord := NewCondExpRecord(e, s, v.Decider().Pcs(), rt.Some("CondExp"))
		uidCondExp := v.SymbExLog().OpenScope(condExpRecord)
		return ev.Eval(s, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Joiner.Join(s1, v1, analysisInfos, true,
				func(s2 *State, v2 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
					return Brancher.Branch(s2.Copy(func(c *StateFields) { c.parallelizeBranches = false }), t0, rt.T2(e0, e0New), v2, analysisInfos.OverrideDependencyType2(silver.InternalObj), false,
						func(s3 *State, v3 Verifier) VerificationResult {
							return ev.Eval(s3.Copy(func(c *StateFields) { c.parallelizeBranches = s2.ParallelizeBranches() }), e1, pve, v3, analysisInfos, func(s4 *State, t4 Term, e4 rt.Option[silver.Exp], v4 Verifier) VerificationResult {
								return QB(s4, rt.T2(t4, e4), v4)
							})
						},
						func(s3 *State, v3 Verifier) VerificationResult {
							return ev.Eval(s3.Copy(func(c *StateFields) { c.parallelizeBranches = s2.ParallelizeBranches() }), e2, pve, v3, analysisInfos, func(s4 *State, t4 Term, e4 rt.Option[silver.Exp], v4 Verifier) VerificationResult {
								return QB(s4, rt.T2(t4, e4), v4)
							})
						})
				},
				func(entries []*JoinDataEntry[any]) (*State, any) {
					/* TODO: If branch(...) took orElse-continuations that are executed if a branch is dead, then then
					   comparisons with t0/Not(t0) wouldn't be necessary. */
					switch len(entries) {
					case 1: // One branch is dead
						return entries[0].S(), entries[0].Data()
					case 2: // Both branches are alive
						data1 := entries[0].Data().(rt.Tuple2[Term, rt.Option[silver.Exp]])
						data2 := entries[1].Data().(rt.Tuple2[Term, rt.Option[silver.Exp]])
						condExp := e0New.Map(func(c silver.Exp) silver.Exp {
							return silver.NewCondExp(c, data1.F2.Get(), data2.F2.Get(), e0.Pos(), e0.Info(), e0.ErrT())
						})
						return entries[0].S().Merge(entries[1].S()), rt.T2(IteObj.Apply(rt.T3(t0, data1.F1, data2.F1)), condExp)
					default:
						panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries: %s", rt.Str(entries))))
					}
				},
				func(s4 *State, r any, v4 Verifier) VerificationResult {
					res := r.(rt.Tuple2[Term, rt.Option[silver.Exp]])
					t3, eNew := res.F1, res.F2
					v4.SymbExLog().CloseScope(uidCondExp)
					return Q(s4, t3, eNew, v4)
				})
		})

	/* Integers */

	case *silver.Add:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, PlusObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewAdd(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.Sub:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, MinusObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewSub(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.Mul:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, TimesObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewMul(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.Div:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, DivObj.Apply, pve, v, analysisInfos, func(s1 *State, tDiv *Div, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return ev.failIfDivByZero(s1, tDiv, e1, e1New, tDiv.P1(), IntLiteralObj.Apply(big.NewInt(0)), pve, v1, analysisInfos, func(s2 *State, t Term, v2 Verifier) VerificationResult {
				return Q(s2, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewDiv(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v2)
			})
		})

	case *silver.Mod:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, ModObj.Apply, pve, v, analysisInfos, func(s1 *State, tMod *Mod, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return ev.failIfDivByZero(s1, tMod, e1, e1New, tMod.P1(), IntLiteralObj.Apply(big.NewInt(0)), pve, v1, analysisInfos, func(s2 *State, t Term, v2 Verifier) VerificationResult {
				return Q(s2, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewMod(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v2)
			})
		})

	case *silver.LeCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, AtMostObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewLeCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.LtCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, LessObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewLtCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.GeCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, AtLeastObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewGeCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.GtCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, GreaterObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewGtCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	/* Permissions */

	case *silver.PermAdd:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, PermPlusObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermAdd(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.PermSub:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, PermMinusObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermSub(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.PermMinus:
		return ev.Eval(s, e.Exp(), pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, PermMinusObj.Apply(rt.T2[Term, Term](NoPerm, t0)), e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermMinus(e0p, e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.PermMul:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, PermTimesObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermMul(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.DebugPermMin:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, PermMinObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewDebugPermMin(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.IntPermMul:
		e0, e1 := e.Left(), e.Right()
		return ev.Eval(s, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return ev.Eval(s1, e1, pve, v1, analysisInfos, func(s2 *State, t1 Term, e1New rt.Option[silver.Exp], v2 Verifier) VerificationResult {
				return Q(s2, IntPermTimesObj.Apply(rt.T2(t0, t1)), e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewIntPermMul(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v2)
			})
		})

	case *silver.PermDiv:
		e0, e1 := e.Left(), e.Right()
		return ev.Eval(s, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return ev.Eval(s1, e1, pve, v1, analysisInfos, func(s2 *State, t1 Term, e1New rt.Option[silver.Exp], v2 Verifier) VerificationResult {
				return ev.failIfDivByZero(s2, PermIntDivObj.Apply(rt.T2(t0, t1)), e1, e1New, t1, IntLiteralObj.Apply(big.NewInt(0)), pve, v2, analysisInfos, func(s3 *State, t Term, v3 Verifier) VerificationResult {
					return Q(s3, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermDiv(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v3)
				})
			})
		})

	case *silver.PermPermDiv:
		e0, e1 := e.Left(), e.Right()
		return ev.Eval(s, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return ev.Eval(s1, e1, pve, v1, analysisInfos, func(s2 *State, t1 Term, e1New rt.Option[silver.Exp], v2 Verifier) VerificationResult {
				return ev.failIfDivByZero(s2, PermPermDivObj.Apply(rt.T2(t0, t1)), e1, e1New, t1, FractionPermLiteralObj.Apply(silver.Common_RationalObj.Apply(big.NewInt(0), big.NewInt(1))), pve, v2, analysisInfos, func(s3 *State, t Term, v3 Verifier) VerificationResult {
					return Q(s3, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermPermDiv(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v3)
				})
			})
		})

	case *silver.PermLeCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, AtMostObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermLeCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.PermLtCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, LessObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermLtCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.PermGeCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, AtLeastObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermGeCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	case *silver.PermGtCmp:
		e0, e1 := e.Left(), e.Right()
		return ev.evalBinOp(s, e0, e1, GreaterObj.Apply, pve, v, analysisInfos, func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp { return silver.NewPermGtCmp(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT()) }), v1)
		})

	/* Others */

	/* Domains not handled directly */
	case *silver.DomainFuncApp:
		funcName, eArgs, m := e.Funcname(), e.Args(), e.TypVarMap()
		return ev.Evals(s, eArgs, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos, func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			inSorts := rt.Map1(tArgs, func(t Term) Sort { return t.Sort() })
			outSort := v1.SymbolConverter().ToSort(e.Typ())
			fi := v1.SymbolConverter().ToFunction2(s.Program().FindDomainFunction(funcName), rt.Append(inSorts, outSort), s.Program())
			dfaP := optionWhenExp(debugOn, func() silver.Exp {
				return silver.NewDomainFuncApp(funcName, eArgsNew.Get(), m, e.Pos(), e.Info(), e.Typ(), e.DomainName(), e.ErrT())
			})
			return Q(s1, AppObj.Apply2(fi, tArgs), dfaP, v1)
		})

	case *silver.BackendFuncApp:
		funcName, eArgs := e.BackendFuncName(), e.Args()
		return ev.Evals(s, eArgs, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos, func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			func_ := s.Program().FindDomainFunction(funcName)
			fi := v1.SymbolConverter().ToFunction(func_, s.Program())
			bfP := optionWhenExp(debugOn, func() silver.Exp {
				return silver.NewBackendFuncApp(funcName, eArgsNew.Get(), e.Pos(), e.Info(), e.Typ(), e.Interpretation(), e.ErrT())
			})
			return Q(s1, AppObj.Apply2(fi, tArgs), bfP, v1)
		})

	case *silver.CurrentPerm:
		resacc := e.Res()
		h := s.PartiallyConsumedHeap().GetOrElse(s.H)
		return ev.EvalResourceAccess(s, resacc, pve, v, analysisInfos, func(s1 *State, identifier ChunkIdentifer, args []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			s1a := s1
			if debugOn && s1.IsRecordingHeaps() {
				s1a = v1.RecordIntermediateHeap2(s1, NewEvalExp(e))
			}
			return v1.HeapSupporter().EvalCurrentPerm(s1a, h, resacc, identifier, args, eArgsNew, v1, analysisInfos, func(s2 *State, t Term, v2 Verifier) VerificationResult {
				return Q(s2, t, optionWhenExp(debugOn, func() silver.Exp { return e }), v2)
			})
		})

	case *silver.ForPerm:
		vars, resourceAccess, body := e.Variables(), e.Resource(), e.Body()

		s1 := s.Copy(func(c *StateFields) { c.h = s.PartiallyConsumedHeap().GetOrElse(s.H) })
		resource := resourceAccess.Res(s.Program())
		args := resourceAccess.ArgsP(s.Program())

		localVars := rt.Map1(vars, func(x *silver.LocalVarDecl) *silver.LocalVar { return x.LocalVar() })
		varPairs := rt.Map1(localVars, func(x *silver.LocalVar) rt.Tuple2[*Var, *silver.LocalVar] {
			return rt.T2(v.Decider().Fresh(x.Name(), v.SymbolConverter().ToSort(x.Typ()),
				OptionWhenDeciderDecider(debugOn, func() silver.PType { return Ast.ExtractPTypeFromExp(x) })), x)
		})

		varsNew := OptionWhenDeciderDecider(debugOn, func() []*silver.LocalVarDecl {
			return rt.Map1(varPairs, func(tv rt.Tuple2[*Var, *silver.LocalVar]) *silver.LocalVarDecl {
				return silver.NewLocalVarDecl(tv.F1.Id().Name(), tv.F2.Typ(), tv.F2.Pos(), tv.F2.Info(), tv.F2.ErrT())
			})
		})
		termExpPair := rt.Map1(varPairs, func(x rt.Tuple2[*Var, *silver.LocalVar]) rt.Tuple2[Term, rt.Option[silver.Exp]] {
			return rt.T2[Term, rt.Option[silver.Exp]](x.F1, optionWhenExp(debugOn, func() silver.Exp {
				return silver.NewLocalVarWithVersion(Ast.SimplifyVariableName(x.F1.Id().Name()), x.F2.Typ(), x.F2.Pos(), x.F2.Info(), x.F2.ErrT())
			}))
		})
		gVars := StoreObj.Apply7(rt.Zip(rt.Up[silver.AbstractLocalVar](localVars), termExpPair))

		s2 := s1.Copy(func(c *StateFields) {
			c.g = s1.G().Plus2(gVars)
			c.quantifiedVariables = rt.Concat(rt.Map1(varPairs, func(p rt.Tuple2[*Var, *silver.LocalVar]) rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]] {
				return rt.T2(p.F1, OptionWhenDeciderDecider(debugOn, func() silver.AbstractLocalVar { return p.F2 }))
			}), s1.QuantifiedVariables())
		})

		return ev.Evals(s2, args, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos, func(s3 *State, ts []Term, es rt.Option[[]silver.Exp], v3 Verifier) VerificationResult {
			possibleConds := v3.HeapSupporter().CollectForPermConditions(s3, resource, varPairs, ts, es)

			var evalOptions func(s *State,
				conds []rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger],
				ts []Term,
				es rt.Option[[]silver.Exp],
				v Verifier,
				QB func(*State, []Term, rt.Option[[]silver.Exp], Verifier) VerificationResult) VerificationResult
			evalOptions = func(s *State,
				conds []rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger],
				ts []Term,
				es rt.Option[[]silver.Exp],
				v Verifier,
				QB func(*State, []Term, rt.Option[[]silver.Exp], Verifier) VerificationResult) VerificationResult {

				if len(conds) > 0 {
					impliesRecord := NewImpliesRecord(nil, s, v.Decider().Pcs(), rt.Some("ForPerm"))
					uidImplies := v.SymbExLog().OpenScope(impliesRecord)
					t, e0, e1, qVars, defs, triggers := conds[0].F1, conds[0].F2.F1, conds[0].F2.F2, conds[0].F3, conds[0].F4, conds[0].F5
					return ev.evalImplies(s.Copy(func(c *StateFields) { c.g = s.G().Plus2(defs) }), t, rt.T2(e0, e1), body, false, pve, v, analysisInfos, func(sNext *State, tImplies Term, bodyNew rt.Option[silver.Exp], vNext Verifier) VerificationResult {
						tQuant := SimplifyingForall.Apply(qVars, tImplies, triggers)
						eQuantNew := optionWhenExp(debugOn, func() silver.Exp {
							return silver.NewForall(varsNew.Get(), []*silver.Trigger{},
								silver.NewImplies(e0, bodyNew.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
								silver.NoPosition, silver.NoInfo, silver.NoTrafos)
						})
						v.SymbExLog().CloseScope(uidImplies)
						return evalOptions(sNext.Copy(func(c *StateFields) { c.g = s3.G() }), conds[1:], rt.Prepend(tQuant, ts),
							OptionWhenDeciderDecider(debugOn, func() []silver.Exp { return rt.Prepend(eQuantNew.Get(), es.Get()) }), vNext, QB)
					})
				}
				return QB(s, ts, es, v)
			}

			return evalOptions(s3, possibleConds, []Term{}, OptionWhenDeciderDecider(debugOn, func() []silver.Exp { return []silver.Exp{} }), v3, func(s4 *State, tConjuncts []Term, eConjuncts rt.Option[[]silver.Exp], v4 Verifier) VerificationResult {
				s5 := s4.Copy(func(c *StateFields) {
					c.h = s.H()
					c.g = s.G()
					c.quantifiedVariables = s.QuantifiedVariables()
				})
				return Q(s5, AndObj.Apply2(tConjuncts), optionWhenExp(debugOn, func() silver.Exp { return Ast.BigAnd(eConjuncts.Get()) }), v4)
			})
		})

	case silver.QuantifiedExp: /*if config.disableLocalEvaluations()*/
		var eQuant silver.QuantifiedExp
		var qantOp Quantifier
		var eTriggers []*silver.Trigger
		switch sourceQuant := e.(type) {
		case *silver.Forall:
			/* It is expected that quantifiers have already been provided with triggers,
			 * either explicitly or by using a trigger generator.
			 */
			eQuant, qantOp, eTriggers = sourceQuant, Forall, sourceQuant.Triggers()
		case *silver.Exists:
			eQuant, qantOp, eTriggers = sourceQuant, Exists, sourceQuant.Triggers()
		case *silver.ForPerm:
			panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected quantified expression %s", rt.Str(sourceQuant))))
		default:
			panic(rt.NewMatchError(e))
		}
		quantWeight := rt.None[int]()
		if w, ok := silver.Info_GetUniqueInfo[*silver.WeightedQuantifier](e.Info()).Unpack(); ok {
			if w.Weight() >= 0 {
				quantWeight = rt.Some(w.Weight())
			} else {
				v.Reporter().Report(silver.NewAnnotationWarning(fmt.Sprintf("Invalid quantifier weight annotation: %s", rt.Str(w))))
			}
		} else if ai, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](e.Info()).Unpack(); ok {
            if ai.HasScopedSourceMap1(){
                quantWeight=sourceAnnotationWeight(ai,func(values silver.SourceAnnotationValuesVector){
                    v.Reporter().Report(silver.NewAnnotationWarning("Invalid quantifier weight annotation: "+sourceAnnotationVectorText(values)))
                })
            } else if ai.Values().Contains("weight"){
			ws := ai.Values().Apply("weight")
			if len(ws) == 1 {
				if n, err := strconv.ParseInt(ws[0], 10, 32); err == nil && n >= 0 {
					quantWeight = rt.Some(int(n))
				}
			}
			if quantWeight.IsEmpty() {
				v.Reporter().Report(silver.NewAnnotationWarning(fmt.Sprintf("Invalid quantifier weight annotation: %s", rt.Str(ws))))
			}
            }
		}

		body := eQuant.Exp()
		// Remove whitespace in identifiers to avoid parsing problems for the axiom profiler.
		// TODO: add flag to enable old behavior for AxiomProfiler
		fallbackName := "l" + strings.ReplaceAll(Ast.SourceLine(e), " ", "")
		posString := fallbackName
		if pos, ok := e.Pos().(silver.AbstractSourcePosition); ok {
			if end, ok := pos.End().Unpack(); ok {
				file := pos.File().String()
				posString = fmt.Sprintf("%s@%d@%d@%d@%d", file, pos.Start().Line(), pos.Start().Column(), end.Line(), end.Column())
			}
		}
		name := fmt.Sprintf("prog.%s", posString)
		s0 := s.Copy(func(c *StateFields) { c.functionRecorder = s.FunctionRecorder().EnterQuantifiedExp(e) })
		return ev.EvalQuantified(s0, qantOp, eQuant.Variables(), []silver.Exp{}, []silver.Exp{body}, rt.Some(eTriggers), name, pve, v, analysisInfos,
			func(s1 *State, tVars []*Var, eVars rt.Option[[]*silver.LocalVarDecl], _ []Term, _ rt.Option[[]silver.Exp],
				aux rt.Option[rt.Tuple5[[]Term, rt.Option[[]silver.Exp], []*Trigger, rt.Tuple2[[]Term, []*Quantification], rt.Option[rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]]]],
				v1 Verifier) VerificationResult {

				if au, ok := aux.Unpack(); ok {
					if len(au.F1) != 1 {
						panic(rt.NewMatchError(aux))
					}
					tBody, bodyNew, tTriggers, tAuxGlobal, tAux, auxExps := au.F1[0], au.F2, au.F3, au.F4.F1, au.F4.F2, au.F5

					tAuxHeapIndep := rt.FlatMap(tAux, func(q *Quantification) []*Quantification {
						return v.QuantifierSupporter().MakeTriggersHeapIndependent(q, v1.Decider().Fresh)
					})
					auxGlobalsExp := auxExps.Map(func(p rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]) *InsertionOrderedSet[DebugExp] { return p.F1 })
					auxNonGlobalsExp := auxExps.Map(func(p rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]) *InsertionOrderedSet[DebugExp] { return p.F2 })
					commentGlobal := "Nested auxiliary terms: globals (aux)"
					v1.Decider().Prover().Comment(func() string { return commentGlobal })
					auxAnalysisInfos := analysisInfos.OverrideDependencyType2(silver.InternalObj).WithMergeInfo(silver.NewNoDependencyAnalysisMerge())
					v1.Decider().Assume4(tAuxGlobal, OptionWhenDeciderDecider(debugOn, func() DebugExp { return DebugExpObj.CreateInstance3(commentGlobal, auxGlobalsExp.Get()) }),
						false, auxAnalysisInfos)
					commentNonGlobals := "Nested auxiliary terms: non-globals (aux)"
					v1.Decider().Prover().Comment(func() string { return commentNonGlobals })
					v1.Decider().Assume4(rt.Up[Term](tAuxHeapIndep), /*tAux*/
						OptionWhenDeciderDecider(debugOn, func() DebugExp { return DebugExpObj.CreateInstance3(commentNonGlobals, auxNonGlobalsExp.Get()) }),
						false, auxAnalysisInfos)
					if rt.Same(qantOp, Exists) {
						// For universal quantification, the non-global auxiliary assumptions will contain the information that
						// forall vars :: all function preconditions are fulfilled.
						// However, if this quantifier is existential, they will only assume that there exist values s.t.
						// all function preconditions hold. This is not enough: We need to know (and have checked that)
						// function preconditions hold for *all* possible values of the quantified variables.
						// So we explicitly add this assumption here.
						debugExp := OptionWhenDeciderDecider(debugOn, func() DebugExp {
							expNew := silver.NewForall(eQuant.Variables(), eTriggers, rt.Head(bodyNew.Get()), e.Pos(), e.Info(), e.ErrT())
							exp := silver.NewForall(eQuant.Variables(), eTriggers, body, e.Pos(), e.Info(), e.ErrT())
							return DebugExpObj.CreateInstance7(exp, expNew)
						})
						v1.Decider().Assume2(QuantificationObj.Apply4(Forall, tVars, FunctionPreconditionTransformer.Transform(tBody, s1.Program()), tTriggers, name, quantWeight), debugExp, analysisInfos)
					}

					tQuant := QuantificationObj.Apply4(qantOp, tVars, tBody, tTriggers, name, quantWeight)
					eQuantNew := optionWhenExp(debugOn, func() silver.Exp {
						return Ast.BuildQuantExp(qantOp, eVars.Get(), rt.Head(bodyNew.Get()), []*silver.Trigger{})
					})
					s2 := s1.Copy(func(c *StateFields) { c.functionRecorder = s1.FunctionRecorder().LeaveQuantifiedExp(e) })
					return Q(s2, tQuant, eQuantNew, v1)
				}

				// This should not happen unless the current path is dead.
				if v1.Decider().CheckSmoke(analysisInfos, true) {
					return InfeasiblePath.ContinueIfExplorationEnabled2(func() VerificationResult { return NewUnreachable() }, func() VerificationResult {
						freshVar := v1.Decider().Fresh3(v1.SymbolConverter().ToSort(e.Typ()), rt.None[silver.PType]())
						return Q(s1, freshVar, rt.None[silver.Exp](), v1)
					})
				}
				failure := ev.CreateFailure3(pve.DueTo(silver.NewInternalReason(e, "Quantifier evaluation failed.")), v1, s1, "quantifier could be evaluated")
				ev.RecordFailedFalseAssertion(s1, v1, analysisInfos)
				freshVar := v1.Decider().Fresh3(v1.SymbolConverter().ToSort(e.Typ()), rt.None[silver.PType]())
				if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
					return failure.Combine(func() VerificationResult { return Q(s1, freshVar, rt.None[silver.Exp](), v1) }, false)
				}
				return failure
			})
	case *silver.FuncApp:
		fapp := e
		funcName, eArgs := fapp.Funcname(), fapp.Args()
		debugOn := Evaluator.DebugOn()
		fn := s.Program().FindFunction(funcName)
		fappSourceInfo := silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(fapp)
		pres := rt.Map1(fn.Pres(), func(pre silver.Exp) silver.Exp {
			return rt.As[silver.Exp](pre.Transform(func(n silver.Node) (silver.Node, bool) {
				/* [Malte 2018-08-20] Two examples of the test suite, one of which is the regression
				 * for Carbon issue #210, fail if the subsequent code that strips out triggers from
				 * exhaled function preconditions, is commented. The code was originally a work-around
				 * for Silicon issue #276. Removing triggers from function preconditions is OK-ish
				 * because they are consumed (exhaled), i.e. asserted. However, the triggers are
				 * also used to internally generated quantifiers, e.g. related to QPs. My hope is that
				 * this hack is no longer needed once heap-dependent triggers are supported.
				 */
				if q, ok := n.(*silver.Forall); ok {
					return silver.NewForall(q.Variables(), []*silver.Trigger{}, q.Exp(), q.Pos(), q.Info(), q.ErrT()), true
				}
				return nil, false
			}, silver.Traverse.Innermost()))
		})
		presWithDAInfo := silver.DependencyAnalysisMergeInfoObj.AttachExpMergeInfo(
			rt.FlatMap(pres, func(pre silver.Exp) []silver.Exp { return pre.TopLevelConjuncts() }), rt.Some(fappSourceInfo))
		eArgsWithDAInfO := silver.DependencyAnalysisMergeInfoObj.AttachExpMergeInfo(eArgs, rt.None[silver.DependencyAnalysisSourceInfo]())

		return Evaluator.evals2(s, eArgsWithDAInfO, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				s1a := s1
				if debugOn && s.IsRecordingHeaps() {
					s1a = v1.RecordIntermediateHeap2(s1, NewEvalExp(fapp))
				}
				// bookkeeper.functionApplications += 1
				joinFunctionArgs := tArgs //++ c2a.quantifiedVariables.filterNot(tArgs.contains)
				debugLabel := v1.GetDebugOldLabel(s1a, fapp.Pos(), rt.None[Heap]())

				funcAppNew := eArgsNew.Map(func(args []silver.Exp) silver.Exp {
					return silver.NewFuncApp(funcName, args, fapp.Pos(), fapp.Info(), fapp.Typ(), fapp.ErrT())
				})
				joinExp := rt.None[silver.Exp]()
				if debugOn {
					if s1a.IsEvalInOld() || rt.Forall(fn.Pres(), func(pre silver.Exp) bool { return pre.IsPure() }) {
						joinExp = rt.Some(funcAppNew.Get())
					} else {
						joinExp = rt.Some[silver.Exp](silver.NewDebugLabelledOld(funcAppNew.Get(), debugLabel, fapp.Pos(), fapp.Info(), fapp.ErrT()))
					}
				}
				/* TODO: Does it matter that the above filterNot does not filter out quantified
				 *       variables that are not "raw" function arguments, but instead are used
				 *       in an expression that is used as a function argument?
				 *       E.g., in
				 *         forall i: Int :: fun(i*i)
				 *       the above filterNot will not remove i from the list of already
				 *       used quantified variables because i does not match i*i.
				 *       Hence, the joinedFApp will take two arguments, namely, i*i and i,
				 *       although the latter is not necessary.
				 */
				return joinerJoin[rt.Tuple2[Term, rt.Option[silver.Exp]], rt.Tuple2[Term, rt.Option[silver.Exp]]](Joiner.DebugOn(), s1a, v1, analysisInfos, true,
					func(s2 *State, v2 Verifier, QB func(*State, rt.Tuple2[Term, rt.Option[silver.Exp]], Verifier) VerificationResult) VerificationResult {

						/* Formal function arguments are instantiated with the corresponding actual arguments
						 * by adding the corresponding bindings to the store. To avoid formals in error messages
						 * and to report actuals instead, we have two choices: the first is two attach a reason
						 * transformer to the partial verification error, as done below; the second is to attach
						 * a node transformer to every formal, as illustrated by NodeBacktranslationTests.scala.
						 * The first approach is slightly simpler and suffices here, though.
						 */
						fargs := rt.Map1(fn.FormalArgs(), func(a silver.AnyLocalVarDecl) *silver.LocalVar {
							return rt.As[*silver.LocalVarDecl](a).LocalVar()
						})
						formalsToActuals := rt.MapOf(rt.Zip(fargs, rt.Up[silver.Node](eArgs))...)
						exampleTrafo := silver.CounterexampleTransformerObj.Apply(func(ce silver.Counterexample) silver.Counterexample {
							if sce, ok := ce.(SiliconCounterexample); ok {
								return sce.WithStore(s2.G())
							}
							return ce
						})
						pvePre := silver.Errors.ErrorWrapperWithExampleTransformer(
							silver.Errors.PreconditionInAppFalse(fapp).WithReasonNodeTransformed(func(reasonOffendingNode silver.ErrorNode) silver.ErrorNode {
								return rt.As[silver.ErrorNode](silver.Node_Replace2(reasonOffendingNode, formalsToActuals))
							}), exampleTrafo)
						var argsExps []rt.Option[silver.Exp]
						if debugOn {
							argsExps = rt.Map1(eArgsNew.Get(), func(a silver.Exp) rt.Option[silver.Exp] { return rt.Some(a) })
						} else {
							argsExps = rt.Fill(len(tArgs), func() rt.Option[silver.Exp] { return rt.None[silver.Exp]() })
						}
						argsPairs := rt.Zip(tArgs, argsExps)
						s2a := s2.Copy(func(c *StateFields) {
							c.g = StoreObj.Apply7(rt.Zip(rt.Up[silver.AbstractLocalVar](fargs), argsPairs))
							c.recordVisited = true
							/* Temporarily disable the recorder: when recording (to later on
							 * translate a particular function fun) and a function application
							 * fapp is hit, then there is no need to record any information
							 * about assertions from fapp's precondition since the latter is not
							 * translated as part of the translation of fun.
							 * Recording such information is even potentially harmful if formals
							 * are not syntactically replaced by actuals but rather bound to
							 * them via the store. Consider the following function:
							 *   function fun(x: Ref)
							 *     requires foo(x) // foo is another function
							 *     ...
							 *   { ... fun(x.next) ...}
							 * For fun(x)'s precondition, a mapping from foo(x) to a snapshot is
							 * recorded. When fun(x.next) is hit, its precondition is consumed,
							 * but without substituting actuals for formals, continuing to
							 * record mappings would add another mapping from foo(x) (which is
							 * actually foo(x.next)) to some potentially different snapshot.
							 * When translating fun(x) to an axiom, the snapshot of foo(x) from
							 * fun(x)'s precondition will be the branch-condition-dependent join
							 * of the recorded snapshots - which is wrong (probably only
							 * incomplete).
							 */
							c.functionRecorder = s2.functionRecorder.ChangeDepthBy(+1)
							c.smDomainNeeded = true
							c.moreJoins = JoinMode.Off()
							if VerifierObj.Config().RespectFunctionPrePermAmounts().Apply() {
								c.assertReadAccessOnly = s2.assertReadAccessOnly /* should currently always be false */
							} else {
								c.assertReadAccessOnly = true
							}
						})
						/* asserting preconditions should never lead to joining with other call-sites of the function. We explicitly remove
						 * sink join infos such that this does not happen. In particular, this resolves imprecision related to function calls
						 * in preconditions */
						precondAnalysisInfos := analysisInfos.RemoveSinkJoinInfos().WithJoinInfo(
							silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Source(), silver.EdgeType.Up()))
						return Consumer.Consumes(s2a, presWithDAInfo, true, func(silver.Exp) silver.PartialVerificationError { return pvePre }, v2, precondAnalysisInfos,
							func(s3 *State, snap rt.Option[Term], v3 Verifier) VerificationResult {
								stateArgs, snapToRecord := v3.HeapSupporter().FunctionAppSnapArgs(s2a, fn, tArgs, snap.Get(), v3)
								preFApp := AppObj.Apply2(FunctionSupporter.PreconditionVersion(v3.SymbolConverter().ToFunction3(fn, s.Program())), rt.Concat(stateArgs, tArgs))
								preExp := rt.None[DebugExp]()
								if debugOn {
									preExp = rt.Some(DebugExpObj.CreateInstance2(
										rt.Some(fmt.Sprintf("precondition of %s(%s) holds", fn.Name(), rt.MkString(eArgsNew.Get(), "", ", ", ""))),
										rt.None[silver.Exp](), rt.None[silver.Exp](), InsertionOrderedSetObj_Empty[DebugExp]()))
								}
								v3.Decider().Assume2(preFApp, preExp, analysisInfos)
								funcAnn := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](fn.Info())
								var tFApp *App
								if a, ok := funcAnn.Unpack(); ok && silver.AnnotationInfo_Contains(a, "opaque") {
									funcAppAnn := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](fapp.Info())
									if a, ok := funcAppAnn.Unpack(); ok && silver.AnnotationInfo_Contains(a, "reveal") {
										tFApp = AppObj.Apply2(v3.SymbolConverter().ToFunction3(fn, s.Program()), rt.Concat(stateArgs, tArgs))
									} else {
										tFApp = AppObj.Apply2(FunctionSupporter.LimitedVersion(v3.SymbolConverter().ToFunction3(fn, s.Program())), rt.Concat(stateArgs, tArgs))
									}
								} else {
									tFApp = AppObj.Apply2(v3.SymbolConverter().ToFunction3(fn, s.Program()), rt.Concat(stateArgs, tArgs))
								}
								fr5 := s3.FunctionRecorder().ChangeDepthBy(-1).
									RecordSnapshot2(fapp, v3.Decider().Pcs().BranchConditions(), snapToRecord)
								s3a := s3.Copy(func(c *StateFields) {
									c.g = s2.g
									c.h = s2.h
									c.recordVisited = s2.recordVisited
									c.functionRecorder = fr5
									c.smDomainNeeded = s2.smDomainNeeded
									c.moreJoins = s2.moreJoins
									c.assertReadAccessOnly = s2.assertReadAccessOnly
								})
								funcAppNewOld := rt.None[silver.Exp]()
								if debugOn {
									if s3a.IsEvalInOld() || rt.Forall(fn.Pres(), func(pre silver.Exp) bool { return pre.IsPure() }) {
										funcAppNewOld = rt.Some(funcAppNew.Get())
									} else {
										funcAppNewOld = rt.Some[silver.Exp](silver.NewDebugLabelledOld(funcAppNew.Get(), debugLabel, fapp.Pos(), fapp.Info(), fapp.ErrT()))
									}
								}
								return QB(s3a, rt.T2[Term, rt.Option[silver.Exp]](tFApp, funcAppNewOld), v3)
							})
						/* TODO: The join-function is heap-independent, and it is not obvious how a
						 *       joined snapshot could be defined and represented
						 */
					},
					func(entries []*JoinDataEntry[rt.Tuple2[Term, rt.Option[silver.Exp]]]) (*State, rt.Tuple2[Term, rt.Option[silver.Exp]]) {
						return Evaluator.join(fn.Typ(), "joined_"+fn.Name(), joinFunctionArgs, joinExp, v1, analysisInfos, entries)
					},
					func(s4 *State, r rt.Tuple2[Term, rt.Option[silver.Exp]], v4 Verifier) VerificationResult {
						v4.Decider().AnalysisHooks().AddCustomDependencies(eArgsWithDAInfO, presWithDAInfo)
						v4.Decider().AnalysisHooks().AddCustomDependencies(presWithDAInfo,
							[]silver.Exp{silver.DependencyAnalysisMergeInfoObj.AttachExpMergeInfo3(fapp, analysisInfos.GetMergeInfo())})
						return Q(s4, r.F1, r.F2, v4)
					})
			})

	case *silver.Unfolding:
		uf := e
		acc, eIn := uf.Acc(), uf.Body()
		pa, ePerm := acc.Loc().(*silver.PredicateAccess), acc.PermExp()
		eArgs, predicateName := pa.Args(), pa.PredicateName()
		debugOn := Evaluator.DebugOn()

		predicate := s.Program().FindPredicate(predicateName)
		if s.Cycles(predicate) < VerifierObj.Config().RecursivePredicateUnfoldings().Apply() {
			v.Decider().StartDebugSubExp()
			return Evaluator.Evals(s, eArgs, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
				func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
					return Evaluator.Eval(s1, ePerm.GetOrElse(func() silver.Exp { return silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos) }), pve, v1, analysisInfos,
						func(s2 *State, tPerm Term, ePermNew rt.Option[silver.Exp], v2 Verifier) VerificationResult {
							s2a := s2
							if debugOn && s1.IsRecordingHeaps() {
								s2a = v2.RecordIntermediateHeap2(s2, NewEvalExp(uf))
							}
							s2Label := v2.GetDebugHeapLabel(s2a, rt.None[Heap]()).GetOrElse(func() string { return "missingUnfoldingHeap" })
							unfoldingNew := eArgsNew.Map(func(args []silver.Exp) silver.Exp {
								return silver.NewUnfolding(
									silver.NewPredicateAccessPredicate(
										silver.NewPredicateAccess(args, pa.PredicateName(), pa.Pos(), pa.Info(), pa.ErrT()),
										rt.Some(ePermNew.Get()), acc.Pos(), acc.Info(), acc.ErrT()),
									uf.Body(), uf.Pos(), uf.Info(), uf.ErrT())
							})
							joinExp := rt.None[silver.Exp]()
							if debugOn {
								if s1.IsEvalInOld() {
									joinExp = rt.Some(unfoldingNew.Get())
								} else {
									joinExp = rt.Some[silver.Exp](silver.NewDebugLabelledOld(unfoldingNew.Get(), v2.GetDebugOldLabel(s2a, uf.Pos(), rt.None[Heap]()), uf.Pos(), uf.Info(), uf.ErrT()))
								}
							}
							return v2.Decider().Assert(Perms.IsPositive(tPerm), analysisInfos, func(isPositive bool) VerificationResult { // TODO: Replace with permissionSupporter.assertNotNegative
								if isPositive {
									return joinerJoin[rt.Tuple2[Term, rt.Option[silver.Exp]], rt.Tuple2[Term, rt.Option[silver.Exp]]](Joiner.DebugOn(), s2a, v2, analysisInfos, true,
										func(s3 *State, v3 Verifier, QB func(*State, rt.Tuple2[Term, rt.Option[silver.Exp]], Verifier) VerificationResult) VerificationResult {
											s3a := s3.IncCycleCounter(predicate).
												Copy(func(c *StateFields) { c.recordVisited = true })
											/* [2014-12-10 Malte] The commented code should replace the code following
											 * it, but using it slows down RingBufferRd.sil significantly. The generated
											 * Z3 output looks nearly identical, so my guess is that it is some kind
											 * of triggering problem, probably related to sequences.
											 */
											// predicateSupporter.unfold(σ, predicate, tArgs, tPerm, pve, c2, pa)((σ1, c3) => {
											//   val c4 = c3.decCycleCounter(predicate)
											//   eval(σ1, eIn, pve, c4)((tIn, c5) =>
											//     QB(tIn, c5))})
											return Consumer.Consume(s3a, acc, true, pve, v3, analysisInfos,
												func(s4 *State, snap rt.Option[Term], v4 Verifier) VerificationResult {
													fr6 := s4.FunctionRecorder().RecordSnapshot(pa, v4.Decider().Pcs().BranchConditions(), snap.Get()).
														ChangeDepthBy(+1)
													s4a := s4.Copy(func(c *StateFields) {
														c.functionRecorder = fr6
														c.constrainableARPs = s1.constrainableARPs
													})

													/* Recording the unfolded predicate's snapshot is necessary in order to create the
													 * additional predicate-based trigger function applications because these are applied
													 * to the function arguments and the predicate snapshot
													 * (see 'predicateTriggers' in FunctionData.scala).
													 */
													if !VerifierObj.Config().DisableFunctionUnfoldTrigger().Apply() {
														// Option.mkString: the sequence itself is the only element.
														eArgsString := rt.MkString(eArgsNew.ToSeq(), "", ", ", "")
														debugExp := rt.None[DebugExp]()
														if debugOn {
															debugExp = rt.Some(DebugExpObj.CreateInstance5(fmt.Sprintf("PredicateTrigger(%s(%s))", predicate.Name(), eArgsString), true))
														}
														v4.Decider().Assume2(AppObj.Apply2(s.PredicateData().Apply(predicate.Name()).TriggerFunction(),
															rt.Prepend(v4.HeapSupporter().PredicateTriggerSnapArg(s4, predicate, snap.Get(), s4.H()), tArgs)), debugExp,
															analysisInfos.OverrideDependencyType2(silver.TriggerObj))
													}
													body := predicate.Body().Get() /* Only non-abstract predicates can be unfolded */
													s4b := s4a.ScalePermissionFactor(tPerm, ePermNew)
													var argsExps []rt.Option[silver.Exp]
													if debugOn {
														argsExps = rt.Map1(eArgsNew.Get(), func(a silver.Exp) rt.Option[silver.Exp] { return rt.Some(a) })
													} else {
														argsExps = rt.Fill(len(tArgs), func() rt.Option[silver.Exp] { return rt.None[silver.Exp]() })
													}
													argsPairs := rt.Zip(tArgs, argsExps)
													insg := s4b.G().Plus2(StoreObj.Apply7(rt.Zip(rt.Map1(predicate.FormalArgs(), func(a silver.AnyLocalVarDecl) silver.AbstractLocalVar {
														return rt.As[*silver.LocalVarDecl](a).LocalVar()
													}), argsPairs)))
													s4c := s4b.Copy(func(c *StateFields) { c.g = insg }).SetConstrainable(s4b.ConstrainableARPs().Iterator(), false)

													if s4c.PredicateData().Apply(predicate.Name()).PredContents().IsDefined() {
														toReplace := rt.MapOf(rt.Zip(rt.Up[Term](s4c.PredicateData().Apply(predicate.Name()).Params().Get()), rt.Prepend(snap.Get(), tArgs))...)
														return PredicateSupporter.ProducePredicateContents(s4c, s4c.PredicateData().Apply(predicate.Name()).PredContents().Get(), toReplace, v4,
															analysisInfos.OverrideDependencyType2(silver.InternalObj), true,
															func(s5 *State, v5 Verifier) VerificationResult {
																s5a := s5.Copy(func(c *StateFields) {
																	c.g = s4b.g
																	c.functionRecorder = s5.functionRecorder.ChangeDepthBy(-1)
																	c.recordVisited = s3.recordVisited
																	c.permissionScalingFactor = s4a.permissionScalingFactor
																	c.permissionScalingFactorExp = s4a.permissionScalingFactorExp
																	c.constrainableARPs = s1.constrainableARPs
																}).DecCycleCounter(predicate)
																s5b := s5a
																if debugOn && s5a.IsRecordingHeaps() {
																	s5b = v5.RecordIntermediateHeap2(s5a, NewEvalExp(uf))
																}
																s5c := v5.StateConsolidator(s5b).ConsolidateOptionally(s5b, v5)
																return Evaluator.Eval(s5c, eIn, pve, v5, analysisInfos,
																	func(s6 *State, t6 Term, e6 rt.Option[silver.Exp], v6 Verifier) VerificationResult {
																		return QB(s6, rt.T2(t6, e6), v6)
																	})
															})
													}
													return Producer.Produce(s4c, v4.HeapSupporter().UnfoldedBodySnapshotFunction(s4c, predicate, tArgs, snap.Get(), s4c.H(), v4), body, pve,
														v4, analysisInfos,
														func(s5 *State, v5 Verifier) VerificationResult {
															s5a := s5.Copy(func(c *StateFields) {
																c.g = s4b.g
																c.functionRecorder = s5.functionRecorder.ChangeDepthBy(-1)
																c.recordVisited = s3.recordVisited
																c.permissionScalingFactor = s4a.permissionScalingFactor
																c.permissionScalingFactorExp = s4a.permissionScalingFactorExp
																c.constrainableARPs = s1.constrainableARPs
															}).DecCycleCounter(predicate)
															s5b := s5a
															if debugOn && s5a.IsRecordingHeaps() {
																s5b = v5.RecordIntermediateHeap2(s5a, NewEvalExp(uf))
															}
															s5c := v5.StateConsolidator(s5b).ConsolidateOptionally(s5b, v5)
															return Evaluator.Eval(s5c, eIn, pve, v5, analysisInfos,
																func(s6 *State, t6 Term, e6 rt.Option[silver.Exp], v6 Verifier) VerificationResult {
																	return QB(s6, rt.T2(t6, e6), v6)
																})
														})
												})
										},
										func(entries []*JoinDataEntry[rt.Tuple2[Term, rt.Option[silver.Exp]]]) (*State, rt.Tuple2[Term, rt.Option[silver.Exp]]) {
											return Evaluator.join(eIn.Typ(), "joined_unfolding",
												rt.Map1(s2.RelevantQuantifiedVariables3(), func(q rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return q.F1 }),
												joinExp, v2, analysisInfos, entries)
										},
										func(s7 *State, r7 rt.Tuple2[Term, rt.Option[silver.Exp]], v7 Verifier) VerificationResult {
											v7.Decider().FinishDebugSubExp(fmt.Sprintf("unfolding of %s(%s) in heap %s", predicate.Name(), rt.MkString(eArgs, "", ", ", ""), s2Label))
											return Q(s7, r7.F1, r7.F2, v7)
										})
								}
								v2.Decider().FinishDebugSubExp(fmt.Sprintf("unfolding of %s(%s) in heap %s", predicate.Name(), rt.MkString(eArgs, "", ", ", ""), s2Label))
								failure := Evaluator.CreateFailure5(pve.DueTo(silver.NewNonPositivePermission(ePerm.Get())), v2, s2, Perms.IsPositive(tPerm),
									ePermNew.Map(func(p silver.Exp) silver.Exp {
										return silver.NewPermGtCmp(p, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), p.Pos(), p.Info(), p.ErrT())
									}))
								Evaluator.RecordFailedFalseAssertion(s2a, v2, analysisInfos)
								freshVar := v2.Decider().Fresh3(v2.SymbolConverter().ToSort(e.Typ()), rt.None[silver.PType]())
								return InfeasiblePath.ContinueAfterFailure(failure, s2a, v2, func() VerificationResult {
									return Q(s2a, freshVar, rt.None[silver.Exp](), v2)
								})
							})
						})
				})
		} else {
			unknownValue := v.Decider().AppliedFresh("recunf", v.SymbolConverter().ToSort(eIn.Typ()),
				rt.Map1(s.RelevantQuantifiedVariables3(), func(q rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return q.F1 }))
			newFuncRec := s.FunctionRecorder().RecordFreshSnapshot(rt.As[Function](unknownValue.Applicable()))
			unknownValueExp := rt.None[silver.Exp]()
			if debugOn {
				unknownValueExp = rt.Some[silver.Exp](silver.NewLocalVarWithVersion("unknownValue", eIn.Typ(), eIn.Pos(), eIn.Info(), eIn.ErrT()))
			}
			return Q(s.Copy(func(c *StateFields) { c.functionRecorder = newFuncRec }), unknownValue, unknownValueExp, v)
		}

	case *silver.Applying:
		apl := e
		wand, eIn := apl.Wand(), apl.Body()
		debugOn := Evaluator.DebugOn()
		joinExp := rt.None[silver.Exp]()
		if debugOn {
			if s.IsEvalInOld() {
				joinExp = rt.Some[silver.Exp](apl)
			} else {
				joinExp = rt.Some[silver.Exp](silver.NewDebugLabelledOld(apl, v.GetDebugOldLabel(s, apl.Pos(), rt.None[Heap]()), apl.Pos(), apl.Info(), apl.ErrT()))
			}
		}
		s0 := s
		if debugOn && s.IsRecordingHeaps() {
			s0 = v.RecordIntermediateHeap2(s, NewEvalExp(apl))
		}
		return joinerJoin[rt.Tuple2[Term, rt.Option[silver.Exp]], rt.Tuple2[Term, rt.Option[silver.Exp]]](Joiner.DebugOn(), s0, v, analysisInfos, true,
			func(s1 *State, v1 Verifier, QB func(*State, rt.Tuple2[Term, rt.Option[silver.Exp]], Verifier) VerificationResult) VerificationResult {
				return MagicWandSupporter.ApplyWand(s1, wand, pve, v1, analysisInfos, func(s2 *State, v2 Verifier) VerificationResult {
					s2a := s2
					if debugOn && s2.IsRecordingHeaps() {
						s2a = v2.RecordIntermediateHeap2(s2, NewEvalExp(apl))
					}
					return Evaluator.Eval(s2a, eIn, pve, v2, analysisInfos,
						func(s3 *State, t Term, eInNew rt.Option[silver.Exp], v3 Verifier) VerificationResult {
							return QB(s3, rt.T2(t, eInNew), v3)
						})
				})
			},
			func(entries []*JoinDataEntry[rt.Tuple2[Term, rt.Option[silver.Exp]]]) (*State, rt.Tuple2[Term, rt.Option[silver.Exp]]) {
				return Evaluator.join(eIn.Typ(), "joined_applying",
					rt.Map1(s.RelevantQuantifiedVariables3(), func(q rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return q.F1 }),
					joinExp, v, analysisInfos, entries)
			},
			func(s4 *State, r4 rt.Tuple2[Term, rt.Option[silver.Exp]], v4 Verifier) VerificationResult {
				return Q(s4, r4.F1, r4.F2, v4)
			})

	case *silver.Asserting:
		eAss, eIn := e.A(), e.Body()
		return Consumer.Consume(s, eAss, false, pve, v, analysisInfos,
			func(s2 *State, _ rt.Option[Term], v2 Verifier) VerificationResult {
				s3 := s2.Copy(func(c *StateFields) {
					c.g = s.g
					c.h = s.h
				})
				return Evaluator.Eval(s3, eIn, pve, v2, analysisInfos, Q)
			})

	/* Sequences */

	case *silver.SeqContains:
		e0, e1 := e.Elem(), e.S()
		/* Note the reversed order of the arguments! */
		return Evaluator.evalBinOp(s, e1, e0, SeqInObj.Apply, pve, v, analysisInfos,
			func(s1 *State, t Term, e1New rt.Option[silver.Exp], e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewSeqContains(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.SeqIndex:
		e0, e1 := e.S(), e.Idx()
		return Evaluator.evals2(s, []silver.Exp{e0, e1}, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, ts []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				t0, t1 := ts[0], ts[1]
				eNew := esNew.Map(func(es []silver.Exp) silver.Exp {
					return silver.NewSeqIndex(es[0], es[1], e.Pos(), e.Info(), e.ErrT())
				})
				if s1.TriggerExp() {
					return Q(s1, SeqAtObj.Apply(rt.T2(t0, t1)), eNew, v1)
				}
				result := Evaluator.assertSeqIndexBounds(t1, t0, e1, e0, esNew, pve, s1, v1, analysisInfos)
				if _, ok := result.(*Success); ok {
					return Q(s1, SeqAtObj.Apply(rt.T2(t0, t1)), eNew, v1)
				}
				failure := result
				if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
					return failure.Combine(func() VerificationResult { return Q(s1, SeqAtObj.Apply(rt.T2(t0, t1)), eNew, v1) }, false)
				}
				return failure
			})

	case *silver.SeqAppend:
		e0, e1 := e.Left(), e.Right()
		return Evaluator.evalBinOp(s, e0, e1, SeqAppendObj.Apply, pve, v, analysisInfos,
			func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewSeqAppend(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.SeqDrop:
		e0, e1 := e.S(), e.N()
		return Evaluator.evalBinOp(s, e0, e1, SeqDropObj.Apply, pve, v, analysisInfos,
			func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewSeqDrop(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.SeqTake:
		e0, e1 := e.S(), e.N()
		return Evaluator.evalBinOp(s, e0, e1, SeqTakeObj.Apply, pve, v, analysisInfos,
			func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewSeqTake(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.SeqLength:
		e0 := e.S()
		return Evaluator.Eval(s, e0, pve, v, analysisInfos,
			func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, SeqLengthObj.Apply(t0), e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewSeqLength(e0p, e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.EmptySeq:
		typ := e.ElemTyp()
		eNew := rt.None[silver.Exp]()
		if Evaluator.DebugOn() {
			eNew = rt.Some[silver.Exp](e)
		}
		return Q(s, SeqNilObj.Apply(v.SymbolConverter().ToSort(typ)), eNew, v)

	case *silver.RangeSeq:
		e0, e1 := e.Low(), e.High()
		return Evaluator.evalBinOp(s, e0, e1, SeqRangedObj.Apply, pve, v, analysisInfos,
			func(s1 *State, t Term, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewRangeSeq(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.SeqUpdate:
		e0, e1, e2 := e.S(), e.Idx(), e.Elem()
		return Evaluator.evals2(s, []silver.Exp{e0, e1, e2}, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, ts []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				t0, t1, t2 := ts[0], ts[1], ts[2]
				eNew := esNew.Map(func(es []silver.Exp) silver.Exp {
					return silver.NewSeqUpdate(es[0], es[1], es[2], e.Pos(), e.Info(), e.ErrT())
				})
				if s1.TriggerExp() {
					return Q(s1, SeqUpdateObj.Apply(rt.T3(t0, t1, t2)), eNew, v1)
				}
				result := Evaluator.assertSeqIndexBounds(t1, t0, e1, e0, esNew, pve, s1, v1, analysisInfos)
				if _, ok := result.(*Success); ok {
					return Q(s1, SeqUpdateObj.Apply(rt.T3(t0, t1, t2)), eNew, v1)
				}
				failure := result
				if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
					return failure.Combine(func() VerificationResult { return Q(s1, SeqUpdateObj.Apply(rt.T3(t0, t1, t2)), eNew, v1) }, false)
				}
				return failure
			})

	case *silver.ExplicitSeq:
		seq := e
		es := seq.Elems()
		return Evaluator.evals2(s, es, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, tEs []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				tSeq := rt.FoldLeft(rt.Tail(tEs), Term(SeqSingletonObj.Apply(rt.Head(tEs))), func(tSeq Term, te Term) Term {
					return SeqAppendObj.Apply(rt.T2[Term, Term](tSeq, SeqSingletonObj.Apply(te)))
				})
				debugExp := rt.None[DebugExp]()
				if Evaluator.DebugOn() {
					expNew := silver.NewEqCmp(
						silver.NewSeqLength(silver.NewExplicitSeq(esNew.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
						silver.NewIntLit(big.NewInt(int64(len(es))), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
						seq.Pos(), seq.Info(), seq.ErrT())
					exp := silver.NewEqCmp(
						silver.NewSeqLength(seq, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
						silver.NewIntLit(big.NewInt(int64(len(es))), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
						seq.Pos(), seq.Info(), seq.ErrT())
					debugExp = rt.Some(DebugExpObj.CreateInstance7(exp, expNew))
				}
				v1.Decider().Assume2(SeqLengthObj.Apply(tSeq).EqEqEq(IntLiteralObj.Apply(big.NewInt(int64(len(es))))), debugExp, analysisInfos)
				return Q(s1, tSeq, esNew.Map(func(en []silver.Exp) silver.Exp {
					return silver.NewExplicitSeq(en, e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	/* Sets and multisets */

	case *silver.EmptySet:
		typ := e.ElemTyp()
		eNew := rt.None[silver.Exp]()
		if Evaluator.DebugOn() {
			eNew = rt.Some[silver.Exp](e)
		}
		return Q(s, EmptySetObj.Apply(v.SymbolConverter().ToSort(typ)), eNew, v)

	case *silver.EmptyMultiset:
		typ := e.ElemTyp()
		eNew := rt.None[silver.Exp]()
		if Evaluator.DebugOn() {
			eNew = rt.Some[silver.Exp](e)
		}
		return Q(s, EmptyMultisetObj.Apply(v.SymbolConverter().ToSort(typ)), eNew, v)

	case *silver.ExplicitSet:
		es := e.Elems()
		return Evaluator.evals2(s, es, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, tEs []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				tSet := rt.FoldLeft(rt.Tail(tEs), Term(SingletonSetObj.Apply(rt.Head(tEs))), func(tSet Term, te Term) Term {
					return SetAddObj.Apply(rt.T2(tSet, te))
				})
				return Q(s1, tSet, esNew.Map(func(es []silver.Exp) silver.Exp {
					return silver.NewExplicitSet(es, e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.ExplicitMultiset:
		es := e.Elems()
		return Evaluator.evals2(s, es, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, tEs []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				tMultiset := rt.FoldLeft(rt.Tail(tEs), Term(SingletonMultisetObj.Apply(rt.Head(tEs))), func(tMultiset Term, te Term) Term {
					return MultisetAddObj.Apply(rt.T2(tMultiset, te))
				})
				return Q(s1, tMultiset, esNew.Map(func(es []silver.Exp) silver.Exp {
					return silver.NewExplicitMultiset(es, e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.AnySetUnion:
		e0, e1 := e.Left(), e.Right()
		switch e.Typ().(type) {
		case *silver.SetType:
			return Evaluator.evalBinOp(s, e0, e1, SetUnionObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *SetUnion, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetUnion(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		case *silver.MultisetType:
			return Evaluator.evalBinOp(s, e0, e1, MultisetUnionObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *MultisetUnion, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetUnion(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of sort %s",
				rt.Str(e), rt.JavaClassName("viper.silver.ast", e), rt.Str(e.Typ()))))
		}

	case *silver.AnySetIntersection:
		e0, e1 := e.Left(), e.Right()
		switch e.Typ().(type) {
		case *silver.SetType:
			return Evaluator.evalBinOp(s, e0, e1, SetIntersectionObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *SetIntersection, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetIntersection(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		case *silver.MultisetType:
			return Evaluator.evalBinOp(s, e0, e1, MultisetIntersectionObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *MultisetIntersection, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetIntersection(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of sort %s",
				rt.Str(e), rt.JavaClassName("viper.silver.ast", e), rt.Str(e.Typ()))))
		}

	case *silver.AnySetSubset:
		e0, e1 := e.Left(), e.Right()
		switch e0.Typ().(type) {
		case *silver.SetType:
			return Evaluator.evalBinOp(s, e0, e1, SetSubsetObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *SetSubset, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetSubset(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		case *silver.MultisetType:
			return Evaluator.evalBinOp(s, e0, e1, MultisetSubsetObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *MultisetSubset, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetSubset(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of sort %s",
				rt.Str(e), rt.JavaClassName("viper.silver.ast", e), rt.Str(e.Typ()))))
		}

	case *silver.AnySetMinus:
		e0, e1 := e.Left(), e.Right()
		switch e.Typ().(type) {
		case *silver.SetType:
			return Evaluator.evalBinOp(s, e0, e1, SetDifferenceObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *SetDifference, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetMinus(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		case *silver.MultisetType:
			return Evaluator.evalBinOp(s, e0, e1, MultisetDifferenceObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *MultisetDifference, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetMinus(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of sort %s",
				rt.Str(e), rt.JavaClassName("viper.silver.ast", e), rt.Str(e.Typ()))))
		}

	case *silver.AnySetContains:
		e0, e1 := e.Elem(), e.S()
		switch e1.Typ().(type) {
		case *silver.SetType:
			return Evaluator.evalBinOp(s, e0, e1, SetInObj.Apply, pve, v, analysisInfos,
				func(s1 *State, t *SetIn, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetContains(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		case *silver.MultisetType:
			return Evaluator.evalBinOp2(s, e0, e1, func(t0 Term, t1 Term) *MultisetCount { return MultisetCountObj.Apply(rt.T2(t1, t0)) }, pve, v, analysisInfos,
				func(s1 *State, t *MultisetCount, e0New rt.Option[silver.Exp], e1New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, t, e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetContains(e0p, e1New.Get(), e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of sort %s",
				rt.Str(e), rt.JavaClassName("viper.silver.ast", e), rt.Str(e.Typ()))))
		}

	case *silver.AnySetCardinality:
		e0 := e.S()
		switch e0.Typ().(type) {
		case *silver.SetType:
			return Evaluator.Eval(s, e0, pve, v, analysisInfos,
				func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, SetCardinalityObj.Apply(t0), e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetCardinality(e0p, e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		case *silver.MultisetType:
			return Evaluator.Eval(s, e0, pve, v, analysisInfos,
				func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Q(s1, MultisetCardinalityObj.Apply(t0), e0New.Map(func(e0p silver.Exp) silver.Exp {
						return silver.NewAnySetCardinality(e0p, e.Pos(), e.Info(), e.ErrT())
					}), v1)
				})
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Expected a (multi)set-typed expression but found %s (%s) of type %s",
				rt.Str(e0), rt.JavaClassName("viper.silver.ast", e0), rt.Str(e0.Typ()))))
		}

	/* Maps */

	case *silver.EmptyMap:
		keyType, valueType := e.KeyType(), e.ValueType()
		eNew := rt.None[silver.Exp]()
		if Evaluator.DebugOn() {
			eNew = rt.Some[silver.Exp](e)
		}
		return Q(s, EmptyMapObj.Apply(rt.T2(v.SymbolConverter().ToSort(keyType), v.SymbolConverter().ToSort(valueType))), eNew, v)

	case *silver.ExplicitMap:
		em := e
		return Evaluator.Eval(s, em.Desugared(), pve, v, analysisInfos,
			func(s1 *State, t0 Term, _ rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				emNew := rt.None[silver.Exp]()
				if Evaluator.DebugOn() {
					emNew = rt.Some[silver.Exp](em)
				}
				return Q(s1, t0, emNew, v1)
			})

	case *silver.MapCardinality:
		base := e.Base()
		return Evaluator.Eval(s, base, pve, v, analysisInfos,
			func(s1 *State, t0 Term, baseNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, MapCardinalityObj.Apply(t0), baseNew.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewMapCardinality(e0p, e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.MapDomain:
		base := e.Base()
		return Evaluator.Eval(s, base, pve, v, analysisInfos,
			func(s1 *State, t0 Term, baseNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, MapDomainObj.Apply(t0), baseNew.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewMapDomain(e0p, e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.MapRange:
		base := e.Base()
		return Evaluator.Eval(s, base, pve, v, analysisInfos,
			func(s1 *State, t0 Term, baseNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Q(s1, MapRangeObj.Apply(t0), baseNew.Map(func(e0p silver.Exp) silver.Exp {
					return silver.NewMapRange(e0p, e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.MapLookup:
		ml := e
		base, key := ml.Base(), ml.Key()
		return Evaluator.evals2(s, []silver.Exp{base, key}, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, ts []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				baseT, keyT := ts[0], ts[1]
				eNew := esNew.Map(func(es []silver.Exp) silver.Exp {
					return silver.NewMapLookup(es[0], es[1], e.Pos(), e.Info(), e.ErrT())
				})
				if s1.TriggerExp() {
					return Q(s1, MapLookupObj.Apply(rt.T2(baseT, keyT)), eNew, v1)
				}
				return v1.Decider().Assert(SetInObj.Apply(rt.T2[Term, Term](keyT, MapDomainObj.Apply(baseT))), analysisInfos, func(isContained bool) VerificationResult {
					if isContained {
						return Q(s1, MapLookupObj.Apply(rt.T2(baseT, keyT)), eNew, v1)
					}
					assertExp := rt.None[silver.Exp]()
					assertExpNew := rt.None[silver.Exp]()
					if Evaluator.DebugOn() {
						assertExp = rt.Some[silver.Exp](silver.NewMapContains(key, base, ml.Pos(), ml.Info(), ml.ErrT()))
						assertExpNew = rt.Some[silver.Exp](silver.NewMapContains(esNew.Get()[1], esNew.Get()[0], ml.Pos(), ml.Info(), ml.ErrT()))
					}
					failure1 := Evaluator.CreateFailure5(pve.DueTo(silver.NewMapKeyNotContained(base, key)), v1, s1, SetInObj.Apply(rt.T2[Term, Term](keyT, MapDomainObj.Apply(baseT))), assertExpNew)
					Evaluator.RecordFailedAssertion(s1, v1, SetInObj.Apply(rt.T2[Term, Term](keyT, MapDomainObj.Apply(baseT))), assertExp, assertExpNew, analysisInfos)
					if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
						return failure1.Combine(func() VerificationResult { return Q(s1, MapLookupObj.Apply(rt.T2(baseT, keyT)), eNew, v1) }, false)
					}
					return failure1
				})
			})

	case *silver.MapUpdate:
		base, key, value := e.Base(), e.Key(), e.Value()
		return Evaluator.evals2(s, []silver.Exp{base, key, value}, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, ts []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				baseT, keyT, valueT := ts[0], ts[1], ts[2]
				return Q(s1, MapUpdateObj.Apply(rt.T3(baseT, keyT, valueT)), esNew.Map(func(es []silver.Exp) silver.Exp {
					return silver.NewMapUpdate(es[0], es[1], es[2], e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	case *silver.MapContains:
		key, base := e.Key(), e.Base()
		return Evaluator.evals2(s, []silver.Exp{key, base}, nil, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, ts []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				keyT, baseT := ts[0], ts[1]
				return Q(s1, SetInObj.Apply(rt.T2[Term, Term](keyT, MapDomainObj.Apply(baseT))), esNew.Map(func(es []silver.Exp) silver.Exp {
					return silver.NewMapContains(es[0], es[1], e.Pos(), e.Info(), e.ErrT())
				}), v1)
			})

	/* Unexpected nodes */

	case *silver.InhaleExhaleExp:
		return Evaluator.CreateFailure3(Consistency.CreateUnexpectedInhaleExhaleExpressionError(e), v, s, "valid AST")

	case *silver.EpsilonPerm,
		*silver.Maplet,
		*silver.FieldAccessPredicate,
		*silver.MagicWand,
		*silver.PredicateAccess,
		*silver.PredicateAccessPredicate,
		silver.ExtensionExp:
		panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected expression %s cannot be symbolically evaluated", rt.Str(e))))
	}

	panic(rt.NewMatchError(e))
}

func (ev *EvaluatorT) assertSeqIndexBounds(tIndex Term, tSeq Term, eIndex silver.Exp, eSeq silver.Exp, expNew rt.Option[[]silver.Exp],
	pve silver.PartialVerificationError, s *State, v Verifier, analysisInfos AnalysisInfos) VerificationResult {

	debugOn := ev.DebugOn()

	assertLtSeqLength := func() VerificationResult {
		indexInBoundsTerm := LessObj.Apply(rt.T2[Term, Term](tIndex, SeqLengthObj.Apply(tSeq)))
		indexInBoundsExp := rt.None[silver.Exp]()
		indexInBoundsExpNew := rt.None[silver.Exp]()
		if debugOn {
			indexInBoundsExp = rt.Some[silver.Exp](silver.NewLtCmp(eIndex,
				silver.NewSeqLength(eSeq, silver.NoPosition, silver.NoInfo, silver.NoTrafos), eIndex.Pos(), eIndex.Info(), eIndex.ErrT()))
			indexInBoundsExpNew = rt.Some[silver.Exp](silver.NewLtCmp(expNew.Get()[1],
				silver.NewSeqLength(expNew.Get()[0], silver.NoPosition, silver.NoInfo, silver.NoTrafos), eIndex.Pos(), eIndex.Info(), eIndex.ErrT()))
		}
		return v.Decider().Assert(indexInBoundsTerm, analysisInfos, func(isInBounds bool) VerificationResult {
			if isInBounds {
				return NewSuccess()
			}
			ev.RecordFailedAssertion(s, v, indexInBoundsTerm, indexInBoundsExp, indexInBoundsExpNew, analysisInfos)
			return ev.CreateFailure5(pve.DueTo(silver.NewSeqIndexExceedsLength(eSeq, eIndex)), v, s, indexInBoundsTerm, indexInBoundsExpNew)
		})
	}

	indexGeZeroTerm := AtLeastObj.Apply(rt.T2[Term, Term](tIndex, IntLiteralObj.Apply(big.NewInt(0))))
	indexGeZeroExp := rt.None[silver.Exp]()
	indexGeZeroExpNew := rt.None[silver.Exp]()
	if debugOn {
		indexGeZeroExp = rt.Some[silver.Exp](silver.NewGeCmp(eIndex,
			silver.NewIntLit(big.NewInt(0), silver.NoPosition, silver.NoInfo, silver.NoTrafos), eIndex.Pos(), eIndex.Info(), eIndex.ErrT()))
		indexGeZeroExpNew = rt.Some[silver.Exp](silver.NewGeCmp(expNew.Get()[1],
			silver.NewIntLit(big.NewInt(0), silver.NoPosition, silver.NoInfo, silver.NoTrafos), eIndex.Pos(), eIndex.Info(), eIndex.ErrT()))
	}
	// lazy val failureIdxNeg: every path below forces it at most once.
	failureIdxNeg := func() VerificationResult {
		return ev.CreateFailure5(pve.DueTo(silver.NewSeqIndexNegative(eSeq, eIndex)), v, s, indexGeZeroTerm, indexGeZeroExpNew)
	}
	return v.Decider().Assert(indexGeZeroTerm, analysisInfos, func(isNonNegative bool) VerificationResult {
		if isNonNegative {
			return assertLtSeqLength()
		}
		if s.RetryLevel() == 0 {
			ev.RecordFailedAssertion(s, v, indexGeZeroTerm, indexGeZeroExp, indexGeZeroExpNew, analysisInfos)
			if v.ReportFurtherErrors() {
				failureIdxGeLen := assertLtSeqLength()
				if _, ok := failureIdxGeLen.(*Success); ok {
					return failureIdxNeg()
				}
				return failureIdxNeg().Combine(func() VerificationResult { return failureIdxGeLen }, false)
			}
			return failureIdxNeg()
		}
		return failureIdxNeg()
	})
}

// evaluatorQuantifiedAux is the tuple passed (as an Option) to the continuation of evalQuantified:
//
//	F1 terms from es2
//	F2 expressions from es2
//	F3 triggers from optTriggers
//	F4 global and non-global auxiliary assumptions
//	F5 global and non-global auxiliary debug expressions
type evaluatorQuantifiedAux = rt.Tuple5[[]Term, rt.Option[[]silver.Exp], []*Trigger, rt.Tuple2[[]Term, []*Quantification], rt.Option[rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]]]

// evaluatorQuantifiedResult is the local `type R` of evalQuantified. Scala's six-tuple of es2 and trigger
// terms is represented by its first five components and, separately, the additional possible triggers.
type evaluatorQuantifiedResult = rt.Tuple4[*State, []Term, rt.Option[[]silver.Exp], rt.Option[rt.Tuple2[evaluatorQuantifiedAux, rt.Map[silver.Exp, Term]]]]

// evaluatorTermData is the join data (Term, Option[ast.Exp]) used by the evaluator's joins.
type evaluatorTermData = rt.Tuple2[Term, rt.Option[silver.Exp]]

// EvalQuantified is evaluator.evalQuantified.
//
// es1 are evaluated and added as path conditions before es2 are evaluated. The arguments of Q are:
// the state, the variables from vars, their declarations, the terms from es1, the expressions from es1,
// the auxiliary data (None if es2 or trigger evaluation did not result in a term because es1 is
// unsatisfiable), and the verifier.
func (e *EvaluatorT) EvalQuantified(s *State,
	quant Quantifier,
	vars []*silver.LocalVarDecl,
	es1 []silver.Exp, /* Are evaluated and added as path conditions before ...*/
	es2 []silver.Exp, /* ... these terms are evaluated */
	optTriggers rt.Option[[]*silver.Trigger],
	name string,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, []*Var, rt.Option[[]*silver.LocalVarDecl], []Term, rt.Option[[]silver.Exp], rt.Option[evaluatorQuantifiedAux], Verifier) VerificationResult) VerificationResult {

	localVars := rt.Map1(vars, func(d *silver.LocalVarDecl) *silver.LocalVar { return d.LocalVar() })

	varPairs := rt.Map1(localVars, func(lv *silver.LocalVar) rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]] {
		return v.Decider().Fresh4(lv)
	})
	tVars := rt.Map1(varPairs, func(p rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]]) *Var { return p.F1 })
	bindings := make([]rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]], 0, len(varPairs))
	newQuantifiedVariables := make([]rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]], 0, len(varPairs))
	for i, p := range varPairs {
		bindings = append(bindings, rt.T2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]](
			localVars[i], rt.T2[Term, rt.Option[silver.Exp]](p.F1, rt.UpOption[silver.Exp](p.F2))))
		newQuantifiedVariables = append(newQuantifiedVariables,
			rt.T2[*Var, rt.Option[silver.AbstractLocalVar]](p.F1, rt.UpOption[silver.AbstractLocalVar](p.F2)))
	}
	gVars := StoreObj.Apply7(bindings)
	s1 := s.Copy(func(c *StateFields) {
		c.g = s.G().Plus2(gVars)
		c.quantifiedVariables = rt.Concat(newQuantifiedVariables, s.QuantifiedVariables())
		c.recordPossibleTriggers = true
		c.possibleTriggers = rt.EmptyMap[silver.Exp, Term]() // TODO: Why reset possibleTriggers if they are merged with s.possibleTriggers later anyway?
	})

	// Option.when(debugOn)(varPairs map (e => ast.LocalVarDecl(...)))
	varDecls := func() rt.Option[[]*silver.LocalVarDecl] {
		if !e.DebugOn() {
			return rt.None[[]*silver.LocalVarDecl]()
		}
		return rt.Some(rt.Map1(varPairs, func(p rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]]) *silver.LocalVarDecl {
			lv := p.F2.Get()
			return silver.NewLocalVarDecl(lv.Name(), lv.Typ(), lv.Pos(), lv.Info(), lv.ErrT())
		}))
	}

	return ExecutionFlowController.LocallyWithResult(s1, v,
		func(s2 *State, v1 Verifier, QB func(any) VerificationResult) VerificationResult {
			preMark := v1.Decider().SetPathConditionMark()
			return e.Evals(s2, es1, func(silver.Exp) silver.PartialVerificationError { return pve }, v1, analysisInfos,
				func(s3 *State, ts1 []Term, es1New rt.Option[[]silver.Exp], v2 Verifier) VerificationResult {
					bc := AndObj.Apply2(ts1)
					// ME: If bc is unsatisfiable, we are assuming false here. In that case, evaluating es2 and the triggers
					// may not return any value (e.g. if es2 contains a field read for which we don't have permission, a smoke
					// check succeeds, then the continuation for evals(es2) is never invoked). This caused issue #842.
					// In this case, we return None.
					expPair := rt.T2[silver.Exp, rt.Option[silver.Exp]](Ast.BigAnd(es1),
						es1New.Map(func(es []silver.Exp) silver.Exp { return Ast.BigAnd(es) }))
					v2.Decider().SetCurrentBranchCondition(bc, expPair, analysisInfos)
					es2AndTriggerTerms := rt.None[rt.Tuple2[evaluatorQuantifiedAux, rt.Map[silver.Exp, Term]]]()
					finalState := s3
					es2AndTriggerResult := e.Evals(s3, es2, func(silver.Exp) silver.PartialVerificationError { return pve }, v2, analysisInfos,
						func(s4 *State, ts2 []Term, es2New rt.Option[[]silver.Exp], v3 Verifier) VerificationResult {
							silverTriggers := optTriggers.GetOrElse(func() []*silver.Trigger { return nil })
							return e.EvalTriggers(s4, silverTriggers, pve, v3, analysisInfos,
								func(s5 *State, tTriggers []*Trigger, _ Verifier) VerificationResult { // TODO: v4 isn't forward - problem?
									auxGlobals, auxNonGlobalQuants :=
										v3.Decider().Pcs().After(preMark).Quantified(quant, tVars, tTriggers, fmt.Sprintf("%s-aux", name), false, bc)
									auxExps := rt.None[rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]]()
									if e.DebugOn() {
										qvarExps := rt.Map1(varPairs, func(p rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]]) silver.Exp { return p.F2.Get() })
										auxGlobalExps, auxNonGlobalExps := v3.Decider().Pcs().After(preMark).QuantifiedExp(quant, qvarExps, tVars,
											silverTriggers, tTriggers, fmt.Sprintf("%s-aux", name), false, bc)
										auxExps = rt.Some(rt.T2(auxGlobalExps, auxNonGlobalExps))
									}
									additionalPossibleTriggers := rt.EmptyMap[silver.Exp, Term]()
									if s.RecordPossibleTriggers() {
										additionalPossibleTriggers = s5.PossibleTriggers()
									}
									es2AndTriggerTerms = rt.Some(rt.T2(
										rt.T5(ts2, es2New, tTriggers, rt.T2(auxGlobals, auxNonGlobalQuants), auxExps),
										additionalPossibleTriggers))
									finalState = s5
									return NewSuccess()
								})
						})
					return es2AndTriggerResult.Combine(func() VerificationResult {
						return QB(rt.T4(finalState, ts1, es1New, es2AndTriggerTerms))
					}, false)
				})
		},
		func(result any) VerificationResult {
			r := result.(evaluatorQuantifiedResult)
			s2, ts1, es1New1 := r.F1, r.F2, r.F3
			if es2AndTriggers, ok := r.F4.Unpack(); ok {
				aux, additionalPossibleTriggers := es2AndTriggers.F1, es2AndTriggers.F2
				s3 := s.PreserveAfterLocalEvaluation(s2).Copy(func(c *StateFields) {
					c.possibleTriggers = s.PossibleTriggers().PlusPlus(additionalPossibleTriggers)
				})
				// aux.F5 is defined exactly if debugOn holds, i.e. it equals Option.when(debugOn)((eAuxExps.get._1, eAuxExps.get._2))
				return Q(s3, tVars, varDecls(), ts1, es1New1, rt.Some(aux), v)
			}
			s3 := s.PreserveAfterLocalEvaluation(s2).Copy(func(c *StateFields) {
				c.possibleTriggers = s.PossibleTriggers()
			})
			return Q(s3, tVars, varDecls(), ts1, es1New1, rt.None[evaluatorQuantifiedAux](), v)
		})
}

func (e *EvaluatorT) evalImplies(s *State,
	tLhs Term,
	eLhs rt.Tuple2[silver.Exp, rt.Option[silver.Exp]],
	eRhs silver.Exp,
	fromShortCircuitingAnd bool,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult {

	return Joiner.Join(s, v, analysisInfos, true,
		func(s1 *State, v1 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
			return Brancher.Branch(s1.Copy(func(c *StateFields) { c.parallelizeBranches = false }), tLhs, eLhs, v1, analysisInfos, fromShortCircuitingAnd,
				func(s2 *State, v2 Verifier) VerificationResult {
					return e.Eval(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), eRhs, pve, v2, analysisInfos,
						func(s2 *State, tRhs Term, eRhsNew rt.Option[silver.Exp], v2 Verifier) VerificationResult {
							return QB(s2, rt.T2(tRhs, eRhsNew), v2)
						})
				},
				func(s2 *State, v2 Verifier) VerificationResult {
					trueExp := rt.None[silver.Exp]()
					if e.DebugOn() {
						trueExp = rt.Some[silver.Exp](silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
					}
					return QB(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), rt.T2[Term, rt.Option[silver.Exp]](TrueObj, trueExp), v2)
				})
		},
		func(entries []*JoinDataEntry[any]) (*State, any) {
			rt.Assert(len(entries) <= 2, nil)
			s1 := rt.FoldLeft(rt.Tail(entries), rt.Head(entries).S(), func(sAcc *State, entry *JoinDataEntry[any]) *State { return sAcc.Merge(entry.S()) })
			headData := rt.HeadOption(entries).Map(func(entry *JoinDataEntry[any]) evaluatorTermData { return entry.Data().(evaluatorTermData) })
			t := ImpliesObj.Apply(rt.T2(tLhs, headData.Map(func(d evaluatorTermData) Term { return d.F1 }).GetOrElse(func() Term { return TrueObj })))
			exp := eLhs.F2.Map(func(lhs silver.Exp) silver.Exp {
				rhs := headData.Map(func(d evaluatorTermData) silver.Exp { return d.F2.Get() }).GetOrElse(func() silver.Exp {
					return silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				})
				return silver.NewImplies(lhs, rhs, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
			return s1, rt.T2(t, exp)
		},
		func(s3 *State, r3 any, v3 Verifier) VerificationResult {
			data := r3.(evaluatorTermData)
			return Q(s3, data.F1, data.F2, v3)
		})
}

func (e *EvaluatorT) evalInOldState(s *State,
	label string,
	exp silver.Exp,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult {

	h := s.OldHeaps().Apply(label)
	s1 := s.Copy(func(c *StateFields) {
		c.h = h
		c.partiallyConsumedHeap = rt.None[Heap]()
		c.isEvalInOld = true
		c.possibleTriggers = rt.EmptyMap[silver.Exp, Term]()
	})
	s2 := v.StateConsolidator(s1).ConsolidateOptionally(s1, v)

	return e.Eval(s2, exp, pve, v, analysisInfos, func(s3 *State, t Term, eNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
		var newPossibleTriggers rt.Map[silver.Exp, Term]
		if s.RecordPossibleTriggers() {
			// For all new possible trigger expressions e and translated term t,
			// make sure we remember t as the term for old[label](e) instead.
			// If e is not heap-dependent, we also remember t as the term for e.
			newTriggers := s3.PossibleTriggers()

			wrapInOld := func(e1 silver.Exp) silver.Exp {
				if label == VerifierObj.PRE_STATE_LABEL() {
					return silver.NewOld(e1, e1.Pos(), e1.Info(), e1.ErrT())
				}
				return silver.NewLabelledOld(e1, label, e1.Pos(), e1.Info(), e1.ErrT())
			}

			oldPairs := rt.EmptyMap[silver.Exp, Term]()
			for _, entry := range newTriggers.Entries() {
				oldPairs = oldPairs.Updated(wrapInOld(entry.F1), entry.F2)
			}
			oldPairs = oldPairs.PlusPlus(newTriggers.Filter(func(e1 silver.Exp, _ Term) bool { return !e1.IsHeapDependent(s.Program()) }))
			newPossibleTriggers = s.PossibleTriggers().PlusPlus(oldPairs)
		} else {
			newPossibleTriggers = s.PossibleTriggers()
		}
		s4 := s3.Copy(func(c *StateFields) {
			c.h = s.H()
			c.partiallyConsumedHeap = s.PartiallyConsumedHeap()
			c.possibleTriggers = newPossibleTriggers
			c.isEvalInOld = s.IsEvalInOld()
		})
		return Q(s4, t, eNew, v1)
	})
}

// EvalResourceAccess is evaluator.evalResourceAccess.
func (e *EvaluatorT) EvalResourceAccess(s *State, resacc silver.ResourceAccess, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, ChunkIdentifer, []Term, rt.Option[[]silver.Exp], Verifier) VerificationResult) VerificationResult {
	return e.Evals(s, resacc.ArgsP(s.Program()), func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
		func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			return Q(s1, ChunkIdentifier.Apply(resacc.Res(s1.Program()), s1.Program()), tArgs, eArgsNew, v1)
		})
}

// evalBinOp is the overload of evaluator.evalBinOp whose termOp takes a pair of terms.
func (e *EvaluatorT) evalBinOp[T Term](s *State,
	e0 silver.Exp,
	e1 silver.Exp,
	termOp func(rt.Tuple2[Term, Term]) T,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, T, rt.Option[silver.Exp], rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult {

	return e.evalBinOp2(s, e0, e1, func(t0 Term, t1 Term) T { return termOp(rt.T2(t0, t1)) }, pve, v, analysisInfos, Q)
}

// evalBinOp2 is the overload of evaluator.evalBinOp whose termOp takes two terms.
func (e *EvaluatorT) evalBinOp2[T Term](s *State,
	e0 silver.Exp,
	e1 silver.Exp,
	termOp func(Term, Term) T,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, T, rt.Option[silver.Exp], rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult {

	return e.Eval(s, e0, pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
		return e.Eval(s1, e1, pve, v1, analysisInfos, func(s2 *State, t1 Term, e1New rt.Option[silver.Exp], v2 Verifier) VerificationResult {
			return Q(s2, termOp(t0, t1), e0New, e1New, v2)
		})
	})
}

func (e *EvaluatorT) failIfDivByZero(s *State,
	t Term,
	eDivisor silver.Exp,
	eDivisorNew rt.Option[silver.Exp],
	tDivisor Term,
	tZero Term,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, Verifier) VerificationResult) VerificationResult {

	// tDivisor !== tZero
	divisorNotZero := NotObj.Apply(EqualsObj.Apply(tDivisor, tZero))
	return v.Decider().Assert(divisorNotZero, analysisInfos, func(ok bool) VerificationResult {
		if ok {
			return Q(s, t, v)
		}
		notZeroExp, notZeroExpNew := rt.None[silver.Exp](), rt.None[silver.Exp]()
		if e.DebugOn() {
			zero := func() silver.Exp {
				return silver.NewIntLit(big.NewInt(0), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			}
			notZeroExp = rt.Some[silver.Exp](silver.NewNeCmp(eDivisor, zero(), eDivisor.Pos(), eDivisor.Info(), eDivisor.ErrT()))
			notZeroExpNew = rt.Some[silver.Exp](silver.NewNeCmp(eDivisorNew.Get(), zero(), eDivisor.Pos(), eDivisor.Info(), eDivisor.ErrT()))
		}
		failure := e.CreateFailure5(pve.DueTo(silver.NewDivisionByZero(eDivisor)), v, s, divisorNotZero, notZeroExpNew)
		e.RecordFailedAssertion(s, v, divisorNotZero, notZeroExp, notZeroExpNew, analysisInfos)
		if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
			return failure.Combine(func() VerificationResult { return Q(s, t, v) }, false)
		}
		return failure
	})
}

// EvalTriggers is the public overload of evaluator.evalTriggers.
func (e *EvaluatorT) EvalTriggers(s *State,
	silverTriggers []*silver.Trigger,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, []*Trigger, Verifier) VerificationResult) VerificationResult {

	return e.evalTriggers(s, rt.Map1(silverTriggers, func(t *silver.Trigger) []silver.Exp { return t.Exps() }), nil, pve, v, analysisInfos,
		func(s1 *State, tTriggersSets [][]Term, v1 Verifier) VerificationResult {
			/* [2015-12-15 Malte]
			 *   Evaluating triggers that did not occur in the body (and whose corresponding term has
			 *   therefore not already been recorded in the context) might introduce new path conditions,
			 *   in particular, new constants/functions and their definitions.
			 *   This is, for example, the case in issue_0147.sil: the trigger generator can potentially
			 *   replace the arithmetic expression `j+1` by a fresh, quantified variable (in the trigger,
			 *   not necessarily in the quantifier body). Since it is part of the receiver of a quantified
			 *   field dereference, the trigger mentioning the fresh variable might only be evaluated when
			 *   evaluating the triggers, potentially leading to a newly introduced field value function.
			 *
			 *   TODO: Currently, new path conditions introduced while evaluating triggers will not be
			 *         added to the auxiliary quantifier, i.e. they will not survive when the scope in
			 *         which the quantifier (resp., its body and its triggers) is evaluated.
			 *         Using such effectively "undefined" symbols in triggers will most likely result in
			 *         incompletenesses because the corresponding quantifiers will not be triggered.
			 */

			return Q(s1, rt.Map1(tTriggersSets, func(ts []Term) *Trigger { return TriggerObj.Apply(ts) }), v1)
		})
}

// evalTriggers evaluates the given list of trigger sets `eTriggerSets` (expressions) and passes the result
// plus the initial trigger sets `tTriggerSets` (terms) to the continuation `Q`.
func (e *EvaluatorT) evalTriggers(s *State,
	eTriggerSets [][]silver.Exp,
	tTriggersSets [][]Term,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, [][]Term, Verifier) VerificationResult) VerificationResult {

	if len(eTriggerSets) == 0 {
		return Q(s, tTriggersSets, v)
	}

	hasHeapTrigger := rt.Exists(eTriggerSets[0], func(exp silver.Exp) bool {
		switch exp.(type) {
		case *silver.FieldAccess, *silver.PredicateAccess, *silver.MagicWand:
			return true
		}
		return false
	})
	if hasHeapTrigger {
		return e.EvalHeapTrigger(s, eTriggerSets[0], pve, v, analysisInfos, func(s1 *State, ts [][]Term, v1 Verifier) VerificationResult {
			return e.evalTriggers(s1, rt.Tail(eTriggerSets), rt.Concat(tTriggersSets, ts), pve, v1, analysisInfos, Q)
		})
	}
	return e.evalTrigger(s, eTriggerSets[0], pve, v, analysisInfos, func(s1 *State, ts []Term, v1 Verifier) VerificationResult {
		return e.evalTriggers(s1, rt.Tail(eTriggerSets), rt.Append(tTriggersSets, ts), pve, v1, analysisInfos, Q)
	})
}

func (e *EvaluatorT) evalTrigger(s *State, exps []silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, []Term, Verifier) VerificationResult) VerificationResult {

	transformPotentialFuncApp := func(t Term) Term {
		if app, ok := t.(*App); ok {
			if fun, ok := app.Applicable().(*HeapDepFun); ok {
				/** Heap-dependent functions that are used as tTriggerSets should be used
				 * in the limited version, because it allows for more instantiations.
				 * Keep this code in sync with [[viper.silicon.supporters.ExpressionTranslator.translate]]
				 *
				 */
				return app.Copy(FunctionSupporter.LimitedVersion(fun), app.Args())
			}
		}
		return t
	}

	var cachedTriggerTerms []Term
	var remainingTriggerExpressions []silver.Exp
	for _, exp := range exps {
		canBeCached := false
		switch exp.(type) {
		case silver.PossibleTrigger, *silver.FieldAccess, *silver.LabelledOld, *silver.Old:
			canBeCached = true
		}
		if canBeCached {
			if t, ok := s.PossibleTriggers().Lookup(exp); ok {
				cachedTriggerTerms = append(cachedTriggerTerms, transformPotentialFuncApp(t))
				continue
			}
		}
		remainingTriggerExpressions = append(remainingTriggerExpressions, exp)
	}

	/* Reasons for why a trigger wasn't recorded while evaluating the body include:
	 *   - It did not occur in the body
	 *   - The evaluation of the body terminated early, for example, because the
	 *     LHS of an implication evaluated to false
	 */

	optRemainingTriggerTerms := rt.None[[]Term]()
	// Setting a mark pushes a scope that needs to be popped again later, see below.
	preMark := v.Decider().SetPathConditionMark()
	numberOfErrorsBefore := v.ErrorsReportedSoFar().Get()
	pcDelta := InsertionOrderedSetObj_Empty[Term]()
	pcDeltaExp := InsertionOrderedSetObj_Empty[DebugExp]()
	functionRecorder := s.FunctionRecorder()

	/* TODO: Evaluate as many remaining expressions as possible, i.e. don't
	 *       stop if evaluating one fails
	 *
	 *       Here is an example where evaluating remainingTriggerExpressions will
	 *       fail: Assume a conjunction f(x) && g(x) where f(x) is the
	 *       precondition of g(x). This gives rise to the trigger {f(x), g(x)}.
	 *       If the two trigger expressions are evaluated individually, evaluating
	 *       the second will fail because its precondition doesn't hold.
	 *       For example, let f(x) be "x in xs" (and assume that this, via other
	 *       path conditions, implies that x != null), and let g(x) be "y.f in xs".
	 *       Evaluating the latter will currently fail when evaluating y.f because
	 *       y on its own (i.e., without having assumed y in xs) might be null.
	 *
	 *       What might be possible is to merely translate (instead of evaluate)
	 *       triggers, where the difference is that translating does not entail
	 *       any checks such as checking for non-nullity.
	 *       In case of applications of heap. dep. functions this won't be
	 *       straight-forward, because the resulting FApp-term expects a snapshot,
	 *       which is computed by (temporarily) consuming the function's
	 *       precondition.
	 *       We could replace each concrete snapshot occurring in an FApp-term by
	 *       a quantified snapshot, but that might make the chosen triggers invalid
	 *       because some trigger sets might no longer cover all quantified
	 *       variables.
	 */

	/* TODO: Use executionFlowController.locally instead of val r = ...; r && { ... }.
	 *       This is currently not possible because executionFlowController.locally will only
	 *       continue after the local block if the block was successful (i.e. if it yielded
	 *       Success()). However, here we want to continue in any case.
	 */

	r := e.Evals(s.Copy(func(c *StateFields) { c.triggerExp = true }), remainingTriggerExpressions,
		func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
		func(s1 *State, remainingTriggerTerms []Term, _ rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			optRemainingTriggerTerms = rt.Some(remainingTriggerTerms)
			pcDelta = v1.Decider().Pcs().After(preMark).Assumptions() //decider.π -- πPre
			pcDeltaExp = v1.Decider().Pcs().After(preMark).AssumptionExps()
			functionRecorder = s1.FunctionRecorder()
			return NewSuccess()
		})

	// Remove all assumptions resulting from evaluating the trigger.
	// IF trigger evaluation was successful, we will assume them again (see success case below).
	// However, they need to be removed for now since they would otherwise be assumed unconditionally
	// (since the preMark layer has no branch conditions), and we can assume them only conditionally.
	// See issue #688 for an example of what happens otherwise.
	v.Decider().Pcs().PopUntilMark(preMark)
	// Reset the number of reported errors; any errors that occurred while evaluating triggers should not count.
	// See issue #992 for an example of what happens otherwise.
	v.ErrorsReportedSoFar().Set(numberOfErrorsBefore)

	if _, isSuccess := r.(*Success); isSuccess && optRemainingTriggerTerms.IsDefined() {
		remainingTriggerTerms := optRemainingTriggerTerms.Get()
		// TODO ake: wrap pcDelta with labels?
		pcDeltaDebugExp := rt.None[DebugExp]()
		if e.DebugOn() {
			pcDeltaDebugExp = rt.Some(DebugExpObj.CreateInstance3("pcDeltaExp", pcDeltaExp))
		}
		v.Decider().Assume4(pcDelta.Iterator(), pcDeltaDebugExp, false, analysisInfos.OverrideDependencyType2(silver.InternalObj))
		return Q(s.Copy(func(c *StateFields) { c.functionRecorder = functionRecorder }),
			v.HeapSupporter().AdaptTriggerTerms(rt.Concat(cachedTriggerTerms, remainingTriggerTerms), s), v)
	}

	for _, exp := range remainingTriggerExpressions {
		v.Reporter().Report(silver.NewWarningsDuringVerification([]*silver.VerifierWarning{
			silver.NewVerifierWarning(fmt.Sprintf("Might not be able to use trigger %s, since it is not evaluated while evaluating the body of the quantifier", rt.Str(exp)), exp.Pos())}))
	}
	return Q(s, v.HeapSupporter().AdaptTriggerTerms(cachedTriggerTerms, s), v)
}

func (e *EvaluatorT) join(joinType silver.Type,
	joinFunctionName string,
	joinFunctionArgs []Term,
	joinedExp rt.Option[silver.Exp],
	v Verifier,
	analysisInfos AnalysisInfos,
	entries []*JoinDataEntry[evaluatorTermData]) (*State, evaluatorTermData) {

	joinSort := v.SymbolConverter().ToSort(joinType)
	rt.Assert(len(entries) > 0, func() string { return "Expected at least one join data entry" })

	// join entries coming from feasible paths only!
	feasibleEntries := rt.Filter(entries, func(entry *JoinDataEntry[evaluatorTermData]) bool {
		return InfeasiblePath.ContributesToJoin(entry.PathConditions())
	})

	switch len(feasibleEntries) {
	case 0:
		/* feasibility checks are disabled and all entries are infeasible, we can return any state and data */
		v.Decider().Pcs().MarkPathInfeasible(true)
		v.Decider().Pcs().SetCurrentInfeasibilityNode(entries[0].PathConditions().InfeasibilityNodeId())
		return entries[0].S(), entries[0].Data()
	case 1:
		/* If there is only one entry, i.e. one branch to join, it is assumed that the other
		 * branch was infeasible, and the branch conditions are therefore ignored.
		 */
		return feasibleEntries[0].S(), feasibleEntries[0].Data()
	default:
		quantifiedVarsSorts := rt.Map1(joinFunctionArgs, func(t Term) Sort { return t.Sort() })
		joinSymbol := v.Decider().Fresh2(joinFunctionName, quantifiedVarsSorts, joinSort)
		joinTerm := AppObj.Apply2(joinSymbol, joinFunctionArgs)

		joinDefEqs := rt.Map1(entries, func(entry *JoinDataEntry[evaluatorTermData]) rt.Tuple3[Term, rt.Option[silver.Exp], rt.Option[silver.Exp]] {
			def := ImpliesObj.Apply(rt.T2(AndObj.Apply2(entry.PathConditions().BranchConditions()),
				BuiltinEqualsObj.Apply(rt.T2[Term, Term](joinTerm, entry.Data().F1))))
			defExp, defExpNew := rt.None[silver.Exp](), rt.None[silver.Exp]()
			if e.DebugOn() {
				bcExps := entry.PathConditions().BranchConditionExps()
				joinedEq := func() silver.Exp {
					return silver.NewEqCmp(joinedExp.Get(), entry.Data().F2.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				}
				defExp = rt.Some[silver.Exp](silver.NewImplies(
					Ast.BigAnd(rt.Map1(bcExps, func(bc rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp { return bc.F1 })),
					joinedEq(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
				defExpNew = rt.Some[silver.Exp](silver.NewImplies(
					Ast.BigAnd(rt.Map1(bcExps, func(bc rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp { return bc.F2.Get() })),
					joinedEq(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
			}
			return rt.Tuple3[Term, rt.Option[silver.Exp], rt.Option[silver.Exp]]{F1: def, F2: defExp, F3: defExpNew}
		})

		sJoined := rt.FoldLeft(rt.Tail(entries), entries[0].S(), func(sAcc *State, entry *JoinDataEntry[evaluatorTermData]) *State {
			return sAcc.Merge(entry.S())
		})
		joinedRecorder := sJoined.FunctionRecorder().RecordPathSymbol(joinSymbol)
		sJoined = sJoined.Copy(func(c *StateFields) { c.functionRecorder = joinedRecorder })

		for _, def := range joinDefEqs {
			v.Decider().Assume(def.F1, def.F2, def.F3, analysisInfos)
		}

		return sJoined, rt.T2[Term, rt.Option[silver.Exp]](joinTerm, joinedExp)
	}
}

// EvalHeapTrigger is evaluator.evalHeapTrigger.
func (e *EvaluatorT) EvalHeapTrigger(s *State, exps []silver.Exp, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, [][]Term, Verifier) VerificationResult) VerificationResult {
	/* Each element of `triggers` is one alternative trigger set; heap encodings may
	 * contribute multiple alternative terms per resource access, multiplying the sets. */
	triggers := [][]Term{{}}
	triggerAxioms := []Term{}
	smDefs := []*SnapshotMapDefinition{}
	sCur := s

	for _, exp := range exps {
		if ra, ok := exp.(silver.ResourceAccess); ok && v.HeapSupporter().HandlesResourceTrigger(ra, s) {
			axioms, trigVariants, smDef, s1 := v.HeapSupporter().ResourceTriggerVariants(ra, sCur, pve, v, analysisInfos)
			multiplied := make([][]Term, 0, len(triggers)*len(trigVariants))
			for _, ts := range triggers {
				for _, variant := range trigVariants {
					multiplied = append(multiplied, rt.Concat(ts, variant))
				}
			}
			triggers = multiplied
			triggerAxioms = rt.Concat(triggerAxioms, axioms)
			smDefs = rt.Concat(smDefs, smDef)
			sCur = s1
		} else {
			e.evalTrigger(s.Copy(func(c *StateFields) { c.triggerExp = true }), []silver.Exp{exp}, pve, v, analysisInfos,
				func(_ *State, t []Term, _ Verifier) VerificationResult {
					triggers = rt.Map1(triggers, func(ts []Term) []Term { return rt.Concat(ts, t) })
					return NewSuccess()
				})
		}
	}

	triggerString := rt.MkString(exps, "", ", ", "")
	triggerDebugExp := rt.None[DebugExp]()
	if e.DebugOn() {
		triggerDebugExp = rt.Some(DebugExpObj.CreateInstance4(fmt.Sprintf("Heap Triggers (%s)", triggerString)))
	}
	v.Decider().Assume4(triggerAxioms, triggerDebugExp, false, analysisInfos.OverrideDependencyType2(silver.TriggerObj))
	fr := sCur.FunctionRecorder()
	for _, smDef := range smDefs {
		fr = fr.RecordFvfAndDomain(smDef)
	}
	return Q(sCur.Copy(func(c *StateFields) { c.functionRecorder = fr }), triggers, v)
}

// evaluatorSeqConstructor is the type of the `constructor: Seq[Term] => Term` parameter of evalSeqShortCircuit.
// Go functions are not comparable, so the companion objects OrObj and AndObj themselves are passed.
type evaluatorSeqConstructor interface {
	Apply2(ts []Term) Term
}

/* Evaluate a sequence of expressions in Order
 * The constructor determines when the evaluation stops
 * Only Or and And are supported for the constructor
 */
func (e *EvaluatorT) evalSeqShortCircuit(constructor evaluatorSeqConstructor,
	s *State,
	exps []silver.Exp,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult {

	isOr := rt.Same(constructor, OrObj)
	rt.Assert(
		isOr || rt.Same(constructor, AndObj),
		func() string { return "Only Or and And are supported as constructors for evalSeqShortCircuit" })

	rt.Assert(len(exps) > 0, func() string { return "Empty sequence of expressions not allowed" })

	var stop Term = FalseObj
	if isOr {
		stop = TrueObj
	}

	return e.Eval(s, exps[0], pve, v, analysisInfos, func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
		if len(exps) == 1 {
			return Q(s1, t0, e0New, v1) // Done, if no expressions left (necessary)
		}
		if rt.Equal(stop, t0) {
			return Q(s1, t0, e0New, v1) // Done, if last expression was true/false for or/and (optimisation)
		}

		var expPair rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]
		if isOr {
			expPair = rt.T2(exps[0], e0New)
		} else {
			expPair = rt.T2[silver.Exp, rt.Option[silver.Exp]](
				silver.NewNot(exps[0], silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				e0New.Map(func(e0 silver.Exp) silver.Exp {
					return silver.NewNot(e0, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				}))
		}
		return Joiner.Join(s1, v1, analysisInfos, true,
			func(s2 *State, v2 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
				condition := t0
				if !isOr {
					condition = NotObj.Apply(t0)
				}
				return Brancher.Branch(s2.Copy(func(c *StateFields) { c.parallelizeBranches = false }), condition, expPair, v2,
					analysisInfos.OverrideDependencyType2(silver.InternalObj), true,
					func(s3 *State, v3 Verifier) VerificationResult {
						return QB(s3.Copy(func(c *StateFields) { c.parallelizeBranches = s2.ParallelizeBranches() }), rt.T2(t0, e0New), v3)
					},
					func(s3 *State, v3 Verifier) VerificationResult {
						return e.evalSeqShortCircuit(constructor, s3.Copy(func(c *StateFields) { c.parallelizeBranches = s2.ParallelizeBranches() }), rt.Tail(exps), pve, v3,
							analysisInfos, func(s2 *State, t2 Term, e2 rt.Option[silver.Exp], v2 Verifier) VerificationResult {
								return QB(s2, rt.T2(t2, e2), v2)
							})
					})
			},
			func(entries []*JoinDataEntry[any]) (*State, any) {
				switch len(entries) {
				case 1:
					return entries[0].S(), entries[0].Data()
				case 2:
					data1 := entries[0].Data().(evaluatorTermData)
					data2 := entries[1].Data().(evaluatorTermData)
					exp := rt.None[silver.Exp]()
					if e.DebugOn() {
						if isOr {
							exp = rt.Some[silver.Exp](silver.NewOr(data1.F2.Get(), data2.F2.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
						} else {
							exp = rt.Some[silver.Exp](silver.NewAnd(data1.F2.Get(), data2.F2.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
						}
					}
					return entries[0].S().Merge(entries[1].S()), rt.T2(constructor.Apply2([]Term{data1.F1, data2.F1}), exp)
				default:
					panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries %s", rt.Str(entries))))
				}
			},
			func(s3 *State, r3 any, v3 Verifier) VerificationResult {
				data := r3.(evaluatorTermData)
				return Q(s3, data.F1, data.F2, v3)
			})
	})
}

// FromShortCircuitingAndT is the private[silicon] case object evaluator.FromShortCircuitingAnd extends ast.Info.
type FromShortCircuitingAndT struct{ _ byte }

var FromShortCircuitingAnd = &FromShortCircuitingAndT{}

func (*FromShortCircuitingAndT) Is_Info()               {}
func (*FromShortCircuitingAndT) Comment() []string      { return nil }
func (*FromShortCircuitingAndT) IsCached() bool         { return false }
func (*FromShortCircuitingAndT) ProductPrefix() string  { return "FromShortCircuitingAnd" }
func (*FromShortCircuitingAndT) ProductElements() []any { return nil }
