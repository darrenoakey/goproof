// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/Consumer.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ConsumptionRules interface {
	SymbolicExecutionRules
	Is_ConsumptionRules()
	// Consume assertion `a` from state `s`.
	//
	// @param s The state to consume the assertion from.
	// @param a The assertion to consume.
	// @param returnSnap Whether a snapshot should be returned or not.
	// @param pve The error to report in case the consumption fails.
	// @param v The verifier to use.
	// @param analysisInfos Information for the dependency analysis.
	// @param Q The continuation to invoke if the consumption succeeded, with the following
	//          arguments: state (1st argument) and verifier (3rd argument) resulting from the
	//          consumption, and a heap snapshot (2bd argument )representing the values of the
	//          consumed partial heap.
	// @return The result of the continuation.
	Consume(s *State, a silver.Exp, returnSnap bool, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
		Q func(*State, rt.Option[Term], Verifier) VerificationResult) VerificationResult
	// Subsequently consumes the assertions `as` (from head to tail), starting in state `s`.
	//
	// `consumes(s, as, _ => pve, v)` should (not yet tested ...) be equivalent to
	// `consume(s, BigAnd(as), pve, v)`, expect that the former allows a more-fine-grained
	// error messages.
	//
	// @param s The state to consume the assertions from.
	// @param as The assertions to consume.
	// @param returnSnap Whether a snapshot should be returned or not.
	// @param pvef The error to report in case a consumption fails. Given assertions `as`, an error
	//             `pvef(as_i)` will be reported if consuming assertion `as_i` fails.
	// @param v @see [[consume]]
	// @param analysisInfos @see [[consume]]
	// @param Q @see [[consume]]
	// @return @see [[consume]]
	Consumes(s *State, as []silver.Exp, returnSnap bool, pvef func(silver.Exp) silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
		Q func(*State, rt.Option[Term], Verifier) VerificationResult) VerificationResult
}

type ConsumerT struct {
	SymbolicExecutionRulesBase
 sourceConsumer *sourceConsumerModuleOwner
 sourceNativeConsumer bool
}

var Consumer = newConsumerT()

func newConsumerT() *ConsumerT {
	x := &ConsumerT{}
	x.InitSelf(x)
	return x
}

func (*ConsumerT) Is_ConsumptionRules() {}

// See the comment in Producer.scala for an overview of the different produce methods: the
// different consume methods provided by the consumer work and interact analogously.

// Consume is consumer.consume.
func (cons *ConsumerT) Consume(s *State, a silver.Exp, returnSnap bool, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, rt.Option[Term], Verifier) VerificationResult) VerificationResult { cons.requireOrdinarySourceConsumer();

	aWhenExhaling := a.WhenExhaling()
	return cons.consumeR(s, s.H(), aWhenExhaling, returnSnap, pve, v, analysisInfos,
		func(s1 *State, h1 Heap, snap rt.Option[Term], v1 Verifier) VerificationResult {
			s2 := s1.Copy(func(c *StateFields) {
				c.h = h1
				c.partiallyConsumedHeap = s.PartiallyConsumedHeap()
			})
			finalSnap := consumerMapOpt(snap, func(sn Term) Term {
				return v1.SnapshotSupporter().FinalizeConsumedSnapshot(s1, s.H(), sn, aWhenExhaling.TopLevelConjuncts(), v1)
			})
			return Q(s2, finalSnap, v1)
		})
}

// Consumes is consumer.consumes.
func (cons *ConsumerT) Consumes(s *State, as []silver.Exp, returnSnap bool, pvef func(silver.Exp) silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, rt.Option[Term], Verifier) VerificationResult) VerificationResult { cons.requireOrdinarySourceConsumer();

	var allTlcs []silver.Exp
	var allPves []silver.PartialVerificationError

	for _, a := range as {
		tlcs := a.WhenExhaling().TopLevelConjuncts()
		for range tlcs {
			allPves = append(allPves, pvef(a))
		}
		allTlcs = append(allTlcs, tlcs...)
	}

	tlcsResult := allTlcs
	return cons.consumeTlcs(s, s.H(), tlcsResult, returnSnap, allPves, v, analysisInfos,
		func(s1 *State, h1 Heap, snap1 rt.Option[Term], v1 Verifier) VerificationResult {
			s2 := s1.Copy(func(c *StateFields) {
				c.h = h1
				c.partiallyConsumedHeap = s.PartiallyConsumedHeap()
			})
			finalSnap := consumerMapOpt(snap1, func(sn Term) Term {
				return v1.SnapshotSupporter().FinalizeConsumedSnapshot(s1, s.H(), sn, tlcsResult, v1)
			})
			return Q(s2, finalSnap, v1)
		})
}

func (cons *ConsumerT) consumeTlcs(s *State, h Heap, tlcs []silver.Exp, returnSnap bool, pves []silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	if len(tlcs) == 0 {
		var snap rt.Option[Term]
		if returnSnap {
			snap = rt.Some(v.SnapshotSupporter().UnitSnapshot())
		} else {
			snap = rt.None[Term]()
		}
		return Q(s, h, snap, v)
	}

	a := tlcs[0]
	pve := pves[0]

	if len(tlcs) == 1 {
		return cons.WrappedConsumeTlc(s, h, a, returnSnap, pve, v, analysisInfos, Q)
	}
	return cons.WrappedConsumeTlc(s, h, a, returnSnap, pve, v, analysisInfos,
		func(s1 *State, h1 Heap, snap1 rt.Option[Term], v1 Verifier) VerificationResult {
			return cons.consumeTlcs(s1, h1, tlcs[1:], returnSnap, pves[1:], v1, analysisInfos,
				func(s2 *State, h2 Heap, snap2 rt.Option[Term], v2 Verifier) VerificationResult {
					sn1, ok1 := snap1.Unpack()
					sn2, ok2 := snap2.Unpack()
					switch {
					case ok1 && ok2 && returnSnap:
						return Q(s2, h2, rt.Some(v2.SnapshotSupporter().CombineSnapshots(s2, sn1, sn2, a, tlcs[1:], v2)), v2)
					case !ok1 && !ok2 && !returnSnap:
						return Q(s2, h2, rt.None[Term](), v2)
					default:
						panic(rt.NewRuntimeException(fmt.Sprintf("Consume returned unexpected snapshot: %s",
							rt.Str(rt.T2(returnSnap, rt.T2(snap1, snap2))))))
					}
				})
		})
}

func (cons *ConsumerT) consumeR(s *State, h Heap, a silver.Exp, returnSnap bool, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	tlcs := a.TopLevelConjuncts()
	pves := make([]silver.PartialVerificationError, len(tlcs))
	for i := range pves {
		pves[i] = pve
	}

	return cons.consumeTlcs(s, h, tlcs, returnSnap, pves, v, analysisInfos, Q)
}

// WrappedConsumeTlc is a wrapper/decorator for consume that injects the following operations:
//   - Logging, see Executor.scala for an explanation
//   - Failure-driven state consolidation
func (cons *ConsumerT) WrappedConsumeTlc(s *State, h Heap, a silver.Exp, returnSnap bool, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult { cons.requireOrdinarySourceConsumer();

	// tryOrFail effects the "main" heap s.h, so we temporarily set the consume-heap h to be the
	// main heap. Note that the main heap is used for evaluating expressions during an ongoing
	// consume.
	sInit := s.Copy(func(c *StateFields) { c.h = h })
	return ExecutionFlowController.TryOrFail2(sInit, v,
		func(s0 *State, v1 Verifier, QS func(*State, any, any, Verifier) VerificationResult) VerificationResult {
			h0 := s0.H()                                        // h0 is h, but potentially consolidated
			s1 := s0.Copy(func(c *StateFields) { c.h = s.H() }) // s1 is s, but the retrying flag might be set

			sepIdentifier := v1.SymbExLog().OpenScope(NewConsumeRecord(a, s1, v.Decider().Pcs()))
			analysisInfos1 := v1.Decider().AnalysisHooks().EnterNode(analysisInfos, a.Info(), a)

			return cons.consumeTlc(s1, h0, a, returnSnap, pve, v1, analysisInfos1,
				func(s2 *State, h2 Heap, snap2 rt.Option[Term], v2 Verifier) VerificationResult {
					v2.SymbExLog().CloseScope(sepIdentifier)
					return QS(s2, h2, snap2, v2)
				})
		},
		func(s2 *State, r1 any, r2 any, v2 Verifier) VerificationResult {
			return Q(s2, rt.As[Heap](r1), rt.As[rt.Option[Term]](r2), v2)
		})
}

func (cons *ConsumerT) consumeTlc(s *State, h Heap, a silver.Exp, returnSnap bool, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	// ATTENTION: Expressions such as `perm(...)` must be evaluated in-place,
	// i.e. in the partially consumed heap which is denoted by `h` here. The
	// evaluator evaluates such expressions in the heap
	// `context.partiallyConsumedHeap`. Hence, this field must be updated every
	// time permissions have been consumed.

	unitOpt := func(verifier Verifier) rt.Option[Term] {
		if returnSnap {
			return rt.Some(verifier.SnapshotSupporter().UnitSnapshot())
		}
		return rt.None[Term]()
	}

	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, false, func() AnalysisInfos { return analysisInfos }) {
		var opt rt.Option[Term]
		if returnSnap {
			opt = rt.Some[Term](UnitObj)
		} else {
			opt = rt.None[Term]()
		}
		return Q(s, h, opt, v)
	}

	v.Logger().Debug(fmt.Sprintf("\nCONSUME %s: %s", SourceLineColumn(a), rt.Str(a)))
	v.Logger().Debug(v.StateFormatter().Format(s, v.Decider().Pcs()))
	v.Logger().Debug("h = " + v.StateFormatter().Format3(h))
	if len(s.ReserveHeaps()) > 0 {
		parts := make([]string, 0, len(s.ReserveHeaps()))
		for _, hr := range s.ReserveHeaps() {
			parts = append(parts, v.StateFormatter().Format3(hr))
		}
		v.Logger().Debug("hR = " + strings.Join(parts, ",\n     "))
	}

	// The Scala match on `a` is evaluated in order; guards that fail fall through to later cases.
	if imp, ok := a.(*silver.Implies); ok && !a.IsPure() && s.MoreJoins().Id() >= JoinMode.Impure().Id() {
		impliesRecord := NewImpliesRecord(imp, s, v.Decider().Pcs(), rt.Some("consume"))
		uidImplies := v.SymbExLog().OpenScope(impliesRecord)
		return cons.consumeConditionalTlcMoreJoins(s, h, imp.Left(), imp.Right(), rt.None[silver.Exp](), uidImplies, returnSnap, pve, v, analysisInfos, Q)
	}

	if imp, ok := a.(*silver.Implies); ok && !a.IsPure() {
		impliesRecord := NewImpliesRecord(imp, s, v.Decider().Pcs(), rt.Some("consume"))
		uidImplies := v.SymbExLog().OpenScope(impliesRecord)
		e0, a0 := imp.Left(), imp.Right()

		return Evaluator.Eval(s, e0, pve, v, analysisInfos,
			func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Brancher.Branch(s1, t0, rt.T2(e0, e0New), v1, analysisInfos, false,
					func(s2 *State, v2 Verifier) VerificationResult {
						return cons.consumeR(s2, h, a0, returnSnap, pve, v2, analysisInfos,
							func(s3 *State, h1 Heap, t1 rt.Option[Term], v3 Verifier) VerificationResult {
								v3.SymbExLog().CloseScope(uidImplies)
								return Q(s3, h1, t1, v3)
							})
					},
					func(s2 *State, v2 Verifier) VerificationResult {
						v2.SymbExLog().CloseScope(uidImplies)
						return Q(s2, h, unitOpt(v2), v2)
					})
			})
	}

	if ite, ok := a.(*silver.CondExp); ok && !a.IsPure() && s.MoreJoins().Id() >= JoinMode.Impure().Id() {
		condExpRecord := NewCondExpRecord(ite, s, v.Decider().Pcs(), rt.Some("consume"))
		uidCondExp := v.SymbExLog().OpenScope(condExpRecord)
		return cons.consumeConditionalTlcMoreJoins(s, h, ite.Cond(), ite.Thn(), rt.Some(ite.Els()), uidCondExp, returnSnap, pve, v, analysisInfos, Q)
	}

	if ite, ok := a.(*silver.CondExp); ok && !a.IsPure() {
		condExpRecord := NewCondExpRecord(ite, s, v.Decider().Pcs(), rt.Some("consume"))
		uidCondExp := v.SymbExLog().OpenScope(condExpRecord)
		e0, a1, a2 := ite.Cond(), ite.Thn(), ite.Els()

		return Evaluator.Eval(s, e0, pve, v, analysisInfos,
			func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Brancher.Branch(s1, t0, rt.T2(e0, e0New), v1, analysisInfos, false,
					func(s2 *State, v2 Verifier) VerificationResult {
						return cons.consumeR(s2, h, a1, returnSnap, pve, v2, analysisInfos,
							func(s3 *State, h1 Heap, t1 rt.Option[Term], v3 Verifier) VerificationResult {
								v3.SymbExLog().CloseScope(uidCondExp)
								return Q(s3, h1, t1, v3)
							})
					},
					func(s2 *State, v2 Verifier) VerificationResult {
						return cons.consumeR(s2, h, a2, returnSnap, pve, v2, analysisInfos,
							func(s3 *State, h1 Heap, t1 rt.Option[Term], v3 Verifier) VerificationResult {
								v3.SymbExLog().CloseScope(uidCondExp)
								return Q(s3, h1, t1, v3)
							})
					})
			})
	}

	if accPred, ok := a.(silver.AccessPredicate); ok {
		eArgs := accPred.Loc().ArgsP(s.Program())
		resource := accPred.Res(s.Program())
		ePerm := accPred.Perm()

		return Evaluator.Evals(s, eArgs, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				return Evaluator.Eval(s1, ePerm, pve, v1, analysisInfos,
					func(s1a *State, tPerm Term, ePermNew rt.Option[silver.Exp], v1a Verifier) VerificationResult {
						return PermissionSupporter.AssertNotNegative(s1a, tPerm, ePerm, ePermNew, pve, v1a, analysisInfos,
							func(s2 *State, v2 Verifier) VerificationResult {
								var loss Term
								_, resIsLocation := resource.(silver.Location)
								if !VerifierObj.Config().UnsafeWildcardOptimization().Apply() ||
									(resIsLocation && s2.PermLocations().Contains(resource.(silver.Location))) {
									loss = PermTimesObj.Apply2(tPerm, s2.PermissionScalingFactor())
								} else {
									loss = WildcardSimplifyingPermTimes.Apply(tPerm, s2.PermissionScalingFactor())
								}
								lossExp := consumerMapOpt(ePermNew, func(p silver.Exp) silver.Exp {
									return silver.NewPermMul(p, s2.PermissionScalingFactorExp().Get(), p.Pos(), p.Info(), p.ErrT())
								})
								s3 := v2.HeapSupporter().TriggerResourceIfNeeded(s2, accPred.Loc(), tArgs, eArgsNew, v2, analysisInfos)
								return v2.HeapSupporter().ConsumeSingle(s3, h, accPred.Loc(), tArgs, eArgsNew, loss, lossExp, returnSnap, pve, v2, analysisInfos,
									func(s4 *State, h4 Heap, snap rt.Option[Term], v4 Verifier) VerificationResult {
										s4a := s4.Copy(func(c *StateFields) {
											c.constrainableARPs = s.ConstrainableARPs()
											c.partiallyConsumedHeap = rt.Some(h4)
										})
										return Q(s4a, h4, snap, v4)
									})
							})
					})
			})
	}

	qpAssertion := rt.None[rt.Tuple3[*silver.Forall, silver.Exp, silver.AccessPredicate]]()
	qpa, isForall := a.(*silver.Forall)
	if isForall {
		qpAssertion = silver.QuantifiedPermissionAssertion.Unapply(qpa)
	}
	if m, ok := qpAssertion.Unpack(); ok {
		forall, cond, accPred := m.F1, m.F2, m.F3
		resAcc := accPred.Loc()
		eArgs := resAcc.ArgsP(s.Program())
		ePerm := accPred.Perm()

		var qid string
		var insuffReason silver.ErrorReason
		switch ap := accPred.(type) {
		case *silver.FieldAccessPredicate:
			fa := ap.Loc().(*silver.FieldAccess)
			insuffReason = silver.NewInsufficientPermission(fa)
			qid = fa.Field().Name()
		case *silver.PredicateAccessPredicate:
			pa := ap.Loc().(*silver.PredicateAccess)
			insuffReason = silver.NewInsufficientPermission(pa)
			qid = pa.PredicateName()
		case *silver.MagicWand:
			insuffReason = silver.NewMagicWandChunkNotFound(ap)
			qid = MagicWandIdentifierObj.Apply(ap, s.Program()).String()
		default:
			panic(rt.NewMatchError(accPred))
		}
		resource := resAcc.Res(s.Program())
		tFormalArgs := s.GetFormalArgVars(resource, v)
		var eFormalArgs rt.Option[[]*silver.LocalVarDecl]
		if cons.DebugOn() {
			eFormalArgs = rt.Some(s.GetFormalArgDecls(resource))
		}
		var optTrigger rt.Option[[]*silver.Trigger]
		if len(forall.Triggers()) > 0 {
			optTrigger = rt.Some(forall.Triggers())
		}
		s0 := s.Copy(func(c *StateFields) { c.functionRecorder = s.FunctionRecorder().EnterQuantifiedExp(qpa) })
		return Evaluator.EvalQuantified(s0, Forall, forall.Variables(), []silver.Exp{cond}, append([]silver.Exp{ePerm}, eArgs...), optTrigger, qid, pve, v, analysisInfos,
			func(s1 *State, qvars []*Var, qvarExps rt.Option[[]*silver.LocalVarDecl], tConds []Term, condNew rt.Option[[]silver.Exp],
				auxOpt rt.Option[evaluatorQuantifiedAux],
				v1 Verifier) VerificationResult {
				if auxOpt.IsDefined() {
					if len(tConds) != 1 {
						panic(rt.NewMatchError(tConds))
					}
					tCond := tConds[0]
					aux := auxOpt.Get()
					tPerm := aux.F1[0]
					tArgs := aux.F1[1:]
					permArgsNew := aux.F2
					tTriggers := aux.F3
					auxGlobals, auxNonGlobals := aux.F4.F1, aux.F4.F2
					auxExps := aux.F5
					return v1.HeapSupporter().ConsumeQuantified(
						s1, h, resource, qvars, qvarExps, tFormalArgs, eFormalArgs, qid, optTrigger, tTriggers,
						auxGlobals, auxNonGlobals,
						consumerMapOpt(auxExps, func(p rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]) *InsertionOrderedSet[DebugExp] {
							return p.F1
						}),
						consumerMapOpt(auxExps, func(p rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]) *InsertionOrderedSet[DebugExp] {
							return p.F2
						}),
						tCond, consumerMapOpt(condNew, func(x []silver.Exp) silver.Exp { return x[0] }), tArgs, consumerMapOpt(permArgsNew, func(x []silver.Exp) []silver.Exp { return x[1:] }),
						tPerm, consumerMapOpt(permArgsNew, func(x []silver.Exp) silver.Exp { return x[0] }),
						returnSnap, pve,
						func() silver.ErrorReason { return silver.NewNegativePermission(ePerm) }, func() silver.ErrorReason { return silver.NewQPAssertionNotInjective(resAcc) }, func() silver.ErrorReason { return insuffReason },
						v1, analysisInfos,
						func(s2 *State, h2 Heap, snap rt.Option[Term], v2 Verifier) VerificationResult {
							s2a := s2.Copy(func(c *StateFields) {
								c.constrainableARPs = s.ConstrainableARPs()
								c.functionRecorder = s2.FunctionRecorder().LeaveQuantifiedExp(qpa)
							})
							return Q(s2a, h2, snap, v2)
						})
				}
				return Q(s1, h, unitOpt(v1), v1)
			})
	}

	if let, ok := a.(*silver.Let); ok && !a.IsPure() {
		return LetSupporter.Handle2(s, let, pve, v, analysisInfos,
			func(s1 *State, g1 Store, body silver.Exp, v1 Verifier) VerificationResult {
				s2 := s1.Copy(func(c *StateFields) { c.g = s1.G().Plus2(g1) })
				return cons.consumeR(s2, h, body, returnSnap, pve, v1, analysisInfos, Q)
			})
	}

	if _, ok := a.(*silver.InhaleExhaleExp); ok {
		return cons.CreateFailure3(Consistency.CreateUnexpectedInhaleExhaleExpressionError(a), v, s, "valid AST")
	}

	// default case
	return cons.evalAndAssert(s, a, returnSnap, pve, v, analysisInfos,
		func(s1 *State, t rt.Option[Term], v1 Verifier) VerificationResult {
			return Q(s1, h, t, v1)
		})
}

func (cons *ConsumerT) consumeConditionalTlcMoreJoins(s *State, h Heap, e0 silver.Exp, a1 silver.Exp, a2 rt.Option[silver.Exp], scopeUid int,
	returnSnap bool, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	debugOn := cons.DebugOn()

	return Evaluator.Eval(s, e0, pve, v, analysisInfos,
		func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			return Joiner.Join(s1, v1, analysisInfos, false,
				func(s1 *State, v1 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
					return Brancher.Branch(s1.Copy(func(c *StateFields) { c.parallelizeBranches = false }), t0, rt.T2(e0, e0New), v1, analysisInfos, false,
						func(s2 *State, v2 Verifier) VerificationResult {
							return cons.consumeR(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), h, a1, returnSnap, pve, v2, analysisInfos,
								func(s3 *State, h1 Heap, t1 rt.Option[Term], v3 Verifier) VerificationResult {
									v3.SymbExLog().CloseScope(scopeUid)
									return QB(s3, rt.T2(h1, t1), v3)
								})
						},
						func(s2 *State, v2 Verifier) VerificationResult {
							if a2.IsDefined() {
								return cons.consumeR(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), h, a2.Get(), returnSnap, pve, v2, analysisInfos,
									func(s3 *State, h1 Heap, t1 rt.Option[Term], v3 Verifier) VerificationResult {
										v3.SymbExLog().CloseScope(scopeUid)
										return QB(s3, rt.T2(h1, t1), v3)
									})
							}
							v2.SymbExLog().CloseScope(scopeUid)
							var unitSnap rt.Option[Term]
							if returnSnap {
								unitSnap = rt.Some(v2.SnapshotSupporter().UnitSnapshot())
							} else {
								unitSnap = rt.None[Term]()
							}
							return QB(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), rt.T2(h, unitSnap), v2)
						})
				},
				func(entries []*JoinDataEntry[any]) (*State, any) {
					var s2 *State
					var data any
					switch len(entries) {
					case 1: // One branch is dead
						s2 = entries[0].S()
						data = entries[0].Data()
					case 2: // Both branches are alive
						entry1, entry2 := entries[0], entries[1]
						d1 := entry1.Data().(rt.Tuple2[Heap, rt.Option[Term]])
						d2 := entry2.Data().(rt.Tuple2[Heap, rt.Option[Term]])
						mergedHeap := StateObj.MergeHeap(
							d1.F1, AndObj.Apply2(entry1.PathConditions().BranchConditions()), consumerDebugBigAnd(debugOn, entry1.PathConditions().BranchConditionExps()),
							d2.F1, AndObj.Apply2(entry2.PathConditions().BranchConditions()), consumerDebugBigAnd(debugOn, entry2.PathConditions().BranchConditionExps()),
							v1, analysisInfos.OverrideSourceInfo(silver.NewStringDependencyAnalysisSourceInfo("conditional join", e0.Pos())))
						var mergedSnap rt.Option[Term]
						if d1.F2.IsDefined() && d2.F2.IsDefined() && returnSnap {
							mergedSnap = rt.Some(IteObj.Apply(rt.T3[Term, Term, Term](AndObj.Apply2(entry1.PathConditions().BranchConditions()), d1.F2.Get(), d2.F2.Get())))
						} else if !d1.F2.IsDefined() && !d2.F2.IsDefined() && !returnSnap {
							mergedSnap = rt.None[Term]()
						} else {
							panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries: %s", rt.Str(entries))))
						}
						s2 = entry1.PathConditionAwareMergeWithoutConsolidation(entry2, v1)
						data = rt.T2(mergedHeap, mergedSnap)
					default:
						panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries: %s", rt.Str(entries))))
					}
					return s2, data
				},
				func(s4 *State, data any, v4 Verifier) VerificationResult {
					d := data.(rt.Tuple2[Heap, rt.Option[Term]])
					return Q(s4, d.F1, d.F2, v4)
				})
		})
}

func (cons *ConsumerT) evalAndAssert(s *State, e silver.Exp, returnSnap bool, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	// It is expected that the partially consumed heap (h in the above implementation of
	// `consume`) has already been assigned to `c.partiallyConsumedHeap`.
	//
	// Switch to the eval heap (σUsed) of magic wand's exhale-ext, if necessary.
	// This is done here already (the evaluator would do it as well) to ensure that the eval
	// heap is consolidated by tryOrFail if the assertion fails.
	// The latter is also the reason for wrapping the assertion check in a tryOrFail block:
	// the tryOrFail that wraps the consumption of each top-level conjunct would not consolidate
	// the right heap.
	s0 := s.Copy(func(c *StateFields) {
		c.h = MagicWandSupporter.GetEvalHeap(s, v)
		c.reserveHeaps = nil
		c.exhaleExt = false
	})

	return ExecutionFlowController.TryOrFail0(s0, v,
		func(s1 *State, v1 Verifier, QS func(*State, Verifier) VerificationResult) VerificationResult {
			return Evaluator.Eval(s1, e, pve, v1, analysisInfos,
				func(s2 *State, t Term, eNew rt.Option[silver.Exp], v2 Verifier) VerificationResult {
					var termToAssert Term = t
					if q, ok := t.(*Quantification); ok {
						transformed := FunctionPreconditionTransformer.Transform(q.Body(), s2.Program())
						var comment string
						if eNew2, ok2 := eNew.Unpack(); ok2 {
							comment = "Function preconditions hold in quantifier: " + eNew2.String()
						} else {
							comment = "Function preconditions hold in quantifier"
						}
						var dbg rt.Option[DebugExp]
						if cons.DebugOn() {
							dbg = rt.Some(DebugExpObj.CreateInstance5(comment, true))
						}
						v2.Decider().Assume2(QuantificationObj.Apply6(q.Q(), q.Vars(), transformed, q.Triggers(), q.Name()+"_precondition", q.IsGlobal(), q.Weight()), dbg, analysisInfos)
						termToAssert = QuantificationObj.Apply6(q.Q(), q.Vars(), ImpliesObj.Apply(rt.T2[Term, Term](transformed, q.Body())), q.Triggers(), q.Name(), q.IsGlobal(), q.Weight())
					}
					return v2.Decider().Assert(termToAssert, analysisInfos, func(ok bool) VerificationResult {
						if ok {
							var dbgE rt.Option[silver.Exp]
							if cons.DebugOn() {
								dbgE = rt.Some(e)
							}
							v2.Decider().Assume(t, dbgE, eNew, analysisInfos.OverrideDependencyType2(silver.InternalObj))
							return QS(s2, v2)
						}
						failure := cons.CreateFailure5(pve.DueTo(silver.NewAssertionFalse(e)), v2, s2, termToAssert, eNew)
						var dbgE rt.Option[silver.Exp]
						if cons.DebugOn() {
							dbgE = rt.Some(e)
						}
						cons.RecordFailedAssertion(s2, v2, t, dbgE, eNew, analysisInfos)
						if s2.RetryLevel() == 0 && v2.ReportFurtherErrors() {
							return failure.Combine(func() VerificationResult { return QS(s2, v2) }, false)
						}
						return failure
					})
				})
		},
		func(s4 *State, v4 Verifier) VerificationResult {
			s4a := s4.Copy(func(c *StateFields) {
				c.h = s.H()
				c.reserveHeaps = s.ReserveHeaps()
				c.exhaleExt = s.ExhaleExt()
			})
			var snap rt.Option[Term]
			if returnSnap {
				snap = rt.Some(v4.SnapshotSupporter().UnitSnapshot())
			} else {
				snap = rt.None[Term]()
			}
			return Q(s4a, snap, v4)
		})
}

// consumerMapOpt is Scala's Option.map.
func consumerMapOpt[A, B any](o rt.Option[A], f func(A) B) rt.Option[B] {
	if x, ok := o.Unpack(); ok {
		return rt.Some(f(x))
	}
	return rt.None[B]()
}

// consumerDebugBigAnd is Option.when(debugOn)(Ast.BigAnd(conds.map(_._2.get))) of the conditional-join merge.
func consumerDebugBigAnd(debugOn bool, conds []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) rt.Option[silver.Exp] {
	if !debugOn {
		return rt.None[silver.Exp]()
	}
	exps := make([]silver.Exp, 0, len(conds))
	for _, c := range conds {
		exps = append(exps, c.F2.Get())
	}
	return rt.Some(Ast.BigAnd(exps))
}
