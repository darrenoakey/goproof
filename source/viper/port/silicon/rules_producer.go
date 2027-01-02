// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/Producer.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ProductionRules interface {
	SymbolicExecutionRules
	Is_ProductionRules()
	/** Produce assertion `a` into state `s`.
	  *
	  * @param s The state to produce the assertion into.
	  * @param sf The heap snapshot determining the values of the produced partial heap.
	  * @param a The assertion to produce.
	  * @param pve The error to report in case the production fails.
	  * @param v The verifier to use.
	  * @param analysisInfos The information attached to the dependency analysis nodes created during the production.
	  * @param Q The continuation to invoke if the production succeeded, with the state and
	  *          the verifier resulting from the production as arguments.
	  * @return The result of the continuation.
	  */
	Produce(s *State,
		sf func(Sort, Verifier) Term,
		a silver.Exp,
		pve silver.PartialVerificationError,
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, Verifier) VerificationResult) VerificationResult

	/** Subsequently produces assertions `as` into state `s`.
	  *
	  * `produces(s, sf, as, _ => pve, v)` should (not yet tested ...) be equivalent to
	  * `produce(s, sf, BigAnd(as), pve, v)`, expect that the former allows a more-fine-grained
	  * error messages.
	  *
	  * @param s The state to produce the assertions into.
	  * @param sf The heap snapshots determining the values of the produced partial heaps.
	  * @param as The assertions to produce.
	  * @param pvef The error to report in case the production fails. Given assertions `as`, an error
	  *             `pvef(as_i)` will be reported if producing assertion `as_i` fails.
	  * @param v @see [[produce]]
	  * @param analysisInfos @see [[produce]]
	  * @param Q @see [[produce]]
	  * @return @see [[produce]]
	  */
	Produces(s *State,
		sf func(Sort, Verifier) Term,
		as []silver.Exp,
		pvef func(silver.Exp) silver.PartialVerificationError,
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, Verifier) VerificationResult) VerificationResult
}

type ProducerT struct {
	SymbolicExecutionRulesBase
 sourceProducer *sourceProducerModuleOwner
 sourceNativeProducer bool
}

var Producer = newProducerT()

func newProducerT() *ProducerT {
	x := &ProducerT{}
	x.InitSelf(x)
	return x
}

func (*ProducerT) Is_ProductionRules() {}

/* Overview of and interaction between the different available produce-methods:
 *   - `produce` and `produces` are the entry methods and intended to be called by *clients*
 *     (e.g. from the executor), but *not* by the implementation of the producer itself
 *     (e.g. recursively).
 *   - Produce methods suffixed with `tlc` (or `tlcs`) expect top-level conjuncts as assertions.
 *     The other produce methods therefore split the given assertion(s) into top-level
 *     conjuncts and forward these to `produceTlcs`.
 *   - `produceTlc` implements the actual symbolic execution rules for producing an assertion,
 *     and `produceTlcs` is basically `produceTlc` lifted to a sequence of assertions
 *     (a continuation-aware fold, if you will).
 *   - Certain operations such as logging need to be performed per produced top-level conjunct.
 *     This is implemented by `wrappedProduceTlc`: a wrapper around (or decorator for)
 *     `produceTlc` that performs additional operations before/after invoking `produceTlc`.
 *     `produceTlcs` therefore repeatedly invokes `wrappedProduceTlc` (and not `produceTlc`
 *     directly)
 *   - `produceR` is intended for recursive calls: it takes an assertion, splits it into
 *     top-level conjuncts and uses `produceTlcs` to produce each of them (hence, each assertion
 *     to produce passes `wrappedProduceTlc` before finally reaching `produceTlc`).
 *   - Note that the splitting into top-level conjuncts performed by `produceR` is not redundant,
 *     although the entry methods such as `produce` split assertions as well: if a client needs
 *     to produce `a1 && (b ==> a2 && a3) && a4`, then the entry method will split the assertion
 *     into the sequence `[a1, b ==> a2 && a3, a4]`, and the recursively produced assertion
 *     `a2 && a3` (after having branched over `b`) needs to be split again.
 */

// Produce is producer.produce.
func (p *ProducerT) Produce(s *State,
	sf func(Sort, Verifier) Term,
	a silver.Exp,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult { p.requireOrdinarySourceProducer();

	aWhenInhaling := a.WhenInhaling()
	return p.produceR(s, v.SnapshotSupporter().AdaptProduceSnapshotFunction(s, sf, aWhenInhaling.TopLevelConjuncts(), v), aWhenInhaling, pve, v, analysisInfos, Q)
}

// Produces is producer.produces.
func (p *ProducerT) Produces(s *State,
	sf func(Sort, Verifier) Term,
	as []silver.Exp,
	pvef func(silver.Exp) silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult { p.requireOrdinarySourceProducer();

	var allTlcs []silver.Exp
	var allPves []silver.PartialVerificationError

	for _, a := range as {
		tlcs := a.WhenInhaling().TopLevelConjuncts()
		for range tlcs {
			allPves = append(allPves, pvef(a))
		}
		allTlcs = append(allTlcs, tlcs...)
	}

	tlcsResult := allTlcs
	return p.produceTlcs(s, v.SnapshotSupporter().AdaptProduceSnapshotFunction(s, sf, tlcsResult, v), tlcsResult, allPves, v, analysisInfos, Q)
}

func (p *ProducerT) produceTlcs(s *State,
	sf func(Sort, Verifier) Term,
	as []silver.Exp,
	pves []silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	if len(as) == 0 {
		return Q(s, v)
	}

	a := as[0].WhenInhaling()
	pve := pves[0]

	analysisInfos1 := v.Decider().AnalysisHooks().EnterNode(analysisInfos, a.Info(), a)
	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return !silver.Expressions.IsKnownWellDefined(a, rt.Some(s.Program())) }, true, func() AnalysisInfos { return analysisInfos1 }) {
		return Q(s, v)
	}

	if len(as) == 1 {
		return p.wrappedProduceTlc(s, sf, a, pve, v, analysisInfos1,
			func(s1 *State, v1 Verifier) VerificationResult {
				return Q(s1, v1)
			})
	}

	return rt.TryCatch(func() VerificationResult {
		pair := v.SnapshotSupporter().CreateSnapshotPair(s, sf, a, Ast.BigAnd(as[1:]), v, analysisInfos1)
		sf0, sf1 := pair.F1, pair.F2
		// TODO: Refactor createSnapshotPair s.t. it can be used with Seq[Exp],
		//       then remove use of BigAnd; for one it is not efficient since
		//       the tail of the (decreasing list parameter as) is BigAnd-ed
		//       over and over again.
		return p.wrappedProduceTlc(s, sf0, a, pve, v, analysisInfos1,
			func(s1 *State, v1 Verifier) VerificationResult {
				return p.produceTlcs(s1, sf1, as[1:], pves[1:], v1, analysisInfos, Q)
			})
	}, func(err error) (VerificationResult, bool) {
		// We will get an IllegalArgumentException from createSnapshotPair if sf(...) returns Unit.
		// This should never happen if we're in a reachable state, so here we check for that
		// (without timeout, since there is no fallback) and stop verifying the current branch.
		if _, isIAE := err.(*rt.IllegalArgumentException); isIAE && v.Decider().CheckSmoke(analysisInfos, true) {
			return InfeasiblePath.ContinueIfExplorationEnabled(func() VerificationResult { return NewUnreachable() }, false, func() VerificationResult { return Q(s, v) }), true
		}
		return nil, false
	}, nil)
}

func (p *ProducerT) produceR(s *State,
	sf func(Sort, Verifier) Term,
	a silver.Exp,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	tlcs := a.TopLevelConjuncts()
	pves := make([]silver.PartialVerificationError, len(tlcs))
	for i := range pves {
		pves[i] = pve
	}

	return p.produceTlcs(s, sf, tlcs, pves, v, analysisInfos, Q)
}

/** Wrapper/decorator for consume that injects the following operations:
  *   - Logging, see Executor.scala for an explanation
  */
func (p *ProducerT) wrappedProduceTlc(s *State,
	sf func(Sort, Verifier) Term,
	a silver.Exp,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return !silver.Expressions.IsKnownWellDefined(a, rt.Some(s.Program())) }, true, func() AnalysisInfos { return analysisInfos }) {
		return Q(s, v)
	}

	sepIdentifier := v.SymbExLog().OpenScope(NewProduceRecord(a, s, v.Decider().Pcs()))
	return p.produceTlc(s, sf, a, pve, v, analysisInfos,
		func(s1 *State, v1 Verifier) VerificationResult {
			v1.SymbExLog().CloseScope(sepIdentifier)
			return Q(s1, v1)
		})
}

// producerEmptySnapshotConstraint performs `emptySnapshotConstraint(sf(sorts.Snap, v)).foreach(c => v.decider.assume(c, ...))`.
func producerEmptySnapshotConstraint(sf func(Sort, Verifier) Term, v Verifier, debugOn bool, analysisInfos AnalysisInfos) {
	if c, ok := v.SnapshotSupporter().EmptySnapshotConstraint(func() Term { return sf(Snap, v) }).Unpack(); ok {
		var dbg rt.Option[DebugExp]
		if debugOn {
			dbg = rt.Some(DebugExpObj.CreateInstance5("Empty snapshot", true))
		}
		v.Decider().Assume2(c, dbg, analysisInfos)
	}
}

func (p *ProducerT) produceTlc(s *State,
	sf func(Sort, Verifier) Term,
	a silver.Exp,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	continuation func(*State, Verifier) VerificationResult) VerificationResult {

	debugOn := p.DebugOn()

	v.Logger().Debug(fmt.Sprintf("\nPRODUCE %s: %s", Ast.SourceLineColumn(a), rt.Str(a)))
	v.Logger().Debug(v.StateFormatter().Format(s, v.Decider().Pcs()))

	Q := func(state *State, verifier Verifier) VerificationResult {
		if state.ExhaleExt() {
			newReserve := rt.Prepend(state.H(), rt.Drop(state.ReserveHeaps(), 1))
			return continuation(state.Copy(func(c *StateFields) { c.reserveHeaps = newReserve }), verifier)
		}
		return continuation(state, verifier)
	}

	// The Scala match on `a` is evaluated in order; guards that fail fall through to later cases.
	if imp, ok := a.(*silver.Implies); ok && !a.IsPure() && s.MoreJoins().Id() >= JoinMode.Impure().Id() {
		impliesRecord := NewImpliesRecord(imp, s, v.Decider().Pcs(), rt.Some("produce"))
		uidImplies := v.SymbExLog().OpenScope(impliesRecord)
		e0, a0 := imp.Left(), imp.Right()

		return Evaluator.Eval(s, e0, pve, v, analysisInfos,
			func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				// The type arguments here are Null because there is no need to pass any join data.
				return Joiner.Join(s1, v1, analysisInfos, false,
					func(s1 *State, v1 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
						return Brancher.Branch(s1.Copy(func(c *StateFields) { c.parallelizeBranches = false }), t0, rt.T2(e0, e0New), v1, analysisInfos, false,
							func(s2 *State, v2 Verifier) VerificationResult {
								return p.produceR(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), sf, a0, pve, v2, analysisInfos,
									func(s3 *State, v3 Verifier) VerificationResult {
										v3.SymbExLog().CloseScope(uidImplies)
										return QB(s3, nil, v3)
									})
							},
							func(s2 *State, v2 Verifier) VerificationResult {
								producerEmptySnapshotConstraint(sf, v2, debugOn, analysisInfos)
								// TODO: Avoid creating a fresh var (by invoking) `sf` that is not used
								// otherwise. In order words, only make this assumption if `sf` has
								// already been used, e.g. in a snapshot equality such as `s0 == (s1, s2)`.
								v2.SymbExLog().CloseScope(uidImplies)
								return QB(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), nil, v2)
							})
					},
					func(entries []*JoinDataEntry[any]) (*State, any) {
						var s2 *State
						switch len(entries) {
						case 1: // One branch is dead
							s2 = entries[0].S()
						case 2: // Both branches are alive
							s2 = entries[0].PathConditionAwareMergeWithoutConsolidation(entries[1], v1)
						default:
							panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries: %s", rt.Str(entries))))
						}
						return s2, nil
					},
					func(s4 *State, _ any, v4 Verifier) VerificationResult { return Q(s4, v4) })
			})
	}

	// Case ast.Implies (no join).
	if imp, ok := a.(*silver.Implies); ok && !a.IsPure() {
		impliesRecord := NewImpliesRecord(imp, s, v.Decider().Pcs(), rt.Some("produce"))
		uidImplies := v.SymbExLog().OpenScope(impliesRecord)
		e0, a0 := imp.Left(), imp.Right()

		return Evaluator.Eval(s, e0, pve, v, analysisInfos,
			func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Brancher.Branch(s1, t0, rt.T2(e0, e0New), v1, analysisInfos, false,
					func(s2 *State, v2 Verifier) VerificationResult {
						return p.produceR(s2, sf, a0, pve, v2, analysisInfos,
							func(s3 *State, v3 Verifier) VerificationResult {
								v3.SymbExLog().CloseScope(uidImplies)
								return Q(s3, v3)
							})
					},
					func(s2 *State, v2 Verifier) VerificationResult {
						producerEmptySnapshotConstraint(sf, v2, debugOn, analysisInfos)
						// TODO: Avoid creating a fresh var (by invoking) `sf` that is not used
						// otherwise. In order words, only make this assumption if `sf` has
						// already been used, e.g. in a snapshot equality such as `s0 == (s1, s2)`.
						v2.SymbExLog().CloseScope(uidImplies)
						return Q(s2, v2)
					})
			})
	}

	// Case ast.CondExp (with join).
	if ite, ok := a.(*silver.CondExp); ok && !a.IsPure() && s.MoreJoins().Id() >= JoinMode.Impure().Id() {
		condExpRecord := NewCondExpRecord(ite, s, v.Decider().Pcs(), rt.Some("produce"))
		uidCondExp := v.SymbExLog().OpenScope(condExpRecord)
		e0, a1, a2 := ite.Cond(), ite.Thn(), ite.Els()

		return Evaluator.Eval(s, e0, pve, v, analysisInfos,
			func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				// The type arguments here are Null because there is no need to pass any join data.
				return Joiner.Join(s1, v1, analysisInfos, false,
					func(s1 *State, v1 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
						return Brancher.Branch(s1.Copy(func(c *StateFields) { c.parallelizeBranches = false }), t0, rt.T2(e0, e0New), v1, analysisInfos, false,
							func(s2 *State, v2 Verifier) VerificationResult {
								return p.produceR(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), sf, a1, pve, v2, analysisInfos,
									func(s3 *State, v3 Verifier) VerificationResult {
										v3.SymbExLog().CloseScope(uidCondExp)
										return QB(s3, nil, v3)
									})
							},
							func(s2 *State, v2 Verifier) VerificationResult {
								return p.produceR(s2.Copy(func(c *StateFields) { c.parallelizeBranches = s1.ParallelizeBranches() }), sf, a2, pve, v2, analysisInfos,
									func(s3 *State, v3 Verifier) VerificationResult {
										v3.SymbExLog().CloseScope(uidCondExp)
										return QB(s3, nil, v3)
									})
							})
					},
					func(entries []*JoinDataEntry[any]) (*State, any) {
						var s2 *State
						switch len(entries) {
						case 1: // One branch is dead
							s2 = entries[0].S()
						case 2: // Both branches are alive
							s2 = entries[0].PathConditionAwareMerge(entries[1], v1)
						default:
							panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries: %s", rt.Str(entries))))
						}
						return s2, nil
					},
					func(s4 *State, _ any, v4 Verifier) VerificationResult { return Q(s4, v4) })
			})
	}

	// Case ast.CondExp (no join).
	if ite, ok := a.(*silver.CondExp); ok && !a.IsPure() {
		condExpRecord := NewCondExpRecord(ite, s, v.Decider().Pcs(), rt.Some("produce"))
		uidCondExp := v.SymbExLog().OpenScope(condExpRecord)
		e0, a1, a2 := ite.Cond(), ite.Thn(), ite.Els()

		return Evaluator.Eval(s, e0, pve, v, analysisInfos,
			func(s1 *State, t0 Term, e0New rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				return Brancher.Branch(s1, t0, rt.T2(e0, e0New), v1, analysisInfos, false,
					func(s2 *State, v2 Verifier) VerificationResult {
						return p.produceR(s2, sf, a1, pve, v2, analysisInfos,
							func(s3 *State, v3 Verifier) VerificationResult {
								v3.SymbExLog().CloseScope(uidCondExp)
								return Q(s3, v3)
							})
					},
					func(s2 *State, v2 Verifier) VerificationResult {
						return p.produceR(s2, sf, a2, pve, v2, analysisInfos,
							func(s3 *State, v3 Verifier) VerificationResult {
								v3.SymbExLog().CloseScope(uidCondExp)
								return Q(s3, v3)
							})
					})
			})
	}

	// Case ast.Let.
	if let, ok := a.(*silver.Let); ok && !a.IsPure() {
		return LetSupporter.Handle2(s, let, pve, v, analysisInfos,
			func(s1 *State, g1 Store, body silver.Exp, v1 Verifier) VerificationResult {
				return p.produceR(s1.Copy(func(c *StateFields) { c.g = s1.G().Plus2(g1) }), sf, body, pve, v1, analysisInfos, Q)
			})
	}

	// Case ast.AccessPredicate.
	if accPred, ok := a.(silver.AccessPredicate); ok {
		eArgs := accPred.Loc().ArgsP(s.Program())
		ePerm := accPred.Perm()
		resource := accPred.Res(s.Program())

		return Evaluator.Evals(s, eArgs, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				return Evaluator.Eval(s1, ePerm, pve, v1, analysisInfos,
					func(s1a *State, tPerm Term, ePermNew rt.Option[silver.Exp], v1a Verifier) VerificationResult {
						return PermissionSupporter.AssertNotNegative(s1a, tPerm, ePerm, ePermNew, pve, v1a, analysisInfos,
							func(s1b *State, v2 Verifier) VerificationResult {
								s2 := s1b.Copy(func(c *StateFields) { c.constrainableARPs = s.ConstrainableARPs() })
								snap := sf(v2.SnapshotSupporter().OptimalSnapshotSort2(resource, s2, v2), v2)
								var gain Term
								_, resIsLocation := resource.(silver.Location)
								if !VerifierObj.Config().UnsafeWildcardOptimization().Apply() ||
									(resIsLocation && s2.PermLocations().Contains(resource.(silver.Location))) {
									gain = PermTimesObj.Apply2(tPerm, s2.PermissionScalingFactor())
								} else {
									gain = WildcardSimplifyingPermTimes.Apply(tPerm, s2.PermissionScalingFactor())
								}
								gainExp := ePermNew.Map(func(pe silver.Exp) silver.Exp {
									return silver.NewPermMul(pe, s2.PermissionScalingFactorExp().Get(), pe.Pos(), pe.Info(), pe.ErrT())
								})
								return v2.HeapSupporter().ProduceSingle(s2, resource, tArgs, eArgsNew, snap, rt.None[silver.Exp](), gain, gainExp, pve, true, v2, analysisInfos, Q)
							})
					})
			})
	}

	// Case quantified permission assertion.
	qpAssertion := rt.None[rt.Tuple3[*silver.Forall, silver.Exp, silver.AccessPredicate]]()
	if fa, ok := a.(*silver.Forall); ok {
		qpAssertion = silver.QuantifiedPermissionAssertion.Unapply(fa)
	}
	if m, ok := qpAssertion.Unpack(); ok {
		forall, cond, accPred := m.F1, m.F2, m.F3
		resource := accPred.Res(s.Program())
		resAcc := accPred.Loc()
		eArgs := resAcc.ArgsP(s.Program())
		tFormalArgs := s.GetFormalArgVars(resource, v)
		var eFormalArgs rt.Option[[]*silver.LocalVarDecl]
		if debugOn {
			eFormalArgs = rt.Some(s.GetFormalArgDecls(resource))
		}
		ePerm := accPred.Perm()
		var qid string
		switch ap := accPred.(type) {
		case *silver.FieldAccessPredicate:
			qid = ap.Loc().(*silver.FieldAccess).Field().Name()
		case *silver.PredicateAccessPredicate:
			qid = ap.Loc().(*silver.PredicateAccess).PredicateName()
		case *silver.MagicWand:
			qid = MagicWandIdentifierObj.Apply(ap, s.Program()).String()
		default:
			panic(rt.NewMatchError(accPred))
		}
		var optTrigger rt.Option[[]*silver.Trigger]
		if len(forall.Triggers()) > 0 {
			optTrigger = rt.Some(forall.Triggers())
		}
		s0 := s.Copy(func(c *StateFields) { c.functionRecorder = s.FunctionRecorder().EnterQuantifiedExp(forall) })
		return Evaluator.EvalQuantified(s0, Forall, forall.Variables(), []silver.Exp{cond}, append([]silver.Exp{ePerm}, eArgs...), optTrigger, qid, pve, v, analysisInfos,
			func(s1 *State, qvars []*Var, qvarExps rt.Option[[]*silver.LocalVarDecl], tConds []Term, eCondNew rt.Option[[]silver.Exp],
				aux rt.Option[evaluatorQuantifiedAux],
				v1 Verifier) VerificationResult {
				if !aux.IsDefined() {
					return Q(s1.Copy(func(c *StateFields) { c.constrainableARPs = s.ConstrainableARPs() }), v1)
				}
				if len(tConds) != 1 {
					panic(rt.NewMatchError(tConds))
				}
				tCond := tConds[0]
				au := aux.Get()
				if len(au.F1) == 0 {
					panic(rt.NewMatchError(au.F1))
				}
				tPerm := au.F1[0]
				tArgs := au.F1[1:]
				permArgs := au.F2
				tTriggers := au.F3
				auxGlobals, auxNonGlobals := au.F4.F1, au.F4.F2
				auxExps := au.F5
				s1a := s1.Copy(func(c *StateFields) { c.constrainableARPs = s.ConstrainableARPs() })
				return v1.HeapSupporter().ProduceQuantified(s1a, sf, forall, resource, qvars, qvarExps, tFormalArgs, eFormalArgs, qid, optTrigger, tTriggers,
					auxGlobals, auxNonGlobals,
					auxExps.Map(func(e rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]) *InsertionOrderedSet[DebugExp] {
						return e.F1
					}),
					auxExps.Map(func(e rt.Tuple2[*InsertionOrderedSet[DebugExp], *InsertionOrderedSet[DebugExp]]) *InsertionOrderedSet[DebugExp] {
						return e.F2
					}),
					tCond, eCondNew.Map(func(x []silver.Exp) silver.Exp { return x[0] }), tArgs,
					permArgs.Map(func(x []silver.Exp) []silver.Exp { return x[1:] }),
					tPerm, permArgs.Map(func(x []silver.Exp) silver.Exp { return x[0] }),
					pve, func() silver.ErrorReason { return silver.NewNegativePermission(ePerm) }, func() silver.ErrorReason { return silver.NewQPAssertionNotInjective(resAcc) }, v1, analysisInfos,
					func(s2 *State, v2 Verifier) VerificationResult {
						return Q(s2.Copy(func(c *StateFields) { c.functionRecorder = s2.FunctionRecorder().LeaveQuantifiedExp(forall) }), v2)
					})
			})
	}

	// Case ast.InhaleExhaleExp.
	if _, ok := a.(*silver.InhaleExhaleExp); ok {
		return p.CreateFailure3(Consistency.CreateUnexpectedInhaleExhaleExpressionError(a), v, s, "valid AST")
	}

	// Any regular expressions, i.e. boolean and arithmetic.
	// TODO: See comment for case ast.Implies above
	producerEmptySnapshotConstraint(sf, v, debugOn, analysisInfos)
	return Evaluator.Eval(s, a, pve, v, analysisInfos,
		func(s1 *State, t Term, aNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			var dbg rt.Option[silver.Exp]
			if debugOn {
				dbg = rt.Some(a)
			}
			v1.Decider().Assume(t, dbg, aNew, analysisInfos)
			return Q(s1, v1)
		})
}
