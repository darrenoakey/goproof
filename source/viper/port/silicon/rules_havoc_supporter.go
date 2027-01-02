// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silicon src/main/scala/rules/HavocSupporter.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// HavocHelperData is the sealed trait HavocHelperData.
//
// This type contains data that is needed to calculate condition guarding whether we
// should replace the snapshot. Different data is needed for `havoc` and `havocall`.
// For more information, see `replacementCond`.
type HavocHelperData interface {
	Is_HavocHelperData()
}

// HavocallData is the case class HavocallData(inverseFunctions, codomainQVars, imagesOfCodomain).
type HavocallData struct {
	inverseFunctions *InverseFunctions
	codomainQVars    []*Var
	imagesOfCodomain []Term
}

func NewHavocallData(inverseFunctions *InverseFunctions, codomainQVars []*Var, imagesOfCodomain []Term) *HavocallData {
	return &HavocallData{inverseFunctions: inverseFunctions, codomainQVars: codomainQVars, imagesOfCodomain: imagesOfCodomain}
}

func (*HavocallData) Is_HavocHelperData()                  {}
func (x *HavocallData) InverseFunctions() *InverseFunctions { return x.inverseFunctions }
func (x *HavocallData) CodomainQVars() []*Var              { return x.codomainQVars }
func (x *HavocallData) ImagesOfCodomain() []Term           { return x.imagesOfCodomain }
func (*HavocallData) ProductPrefix() string                { return "HavocallData" }
func (x *HavocallData) ProductElements() []any {
	return []any{x.inverseFunctions, x.codomainQVars, x.imagesOfCodomain}
}

// HavocOneData is the case class HavocOneData(args).
type HavocOneData struct {
	args []Term
}

func NewHavocOneData(args []Term) *HavocOneData { return &HavocOneData{args: args} }

func (*HavocOneData) Is_HavocHelperData()   {}
func (x *HavocOneData) Args() []Term        { return x.args }
func (*HavocOneData) ProductPrefix() string { return "HavocOneData" }
func (x *HavocOneData) ProductElements() []any {
	return []any{x.args}
}

// HavocSupporterT is the object havocSupporter.
type HavocSupporterT struct {
	SymbolicExecutionRulesBase
}

var HavocSupporter = newHavocSupporterT()

func newHavocSupporterT() *HavocSupporterT {
	x := &HavocSupporterT{}
	x.InitSelf(x)
	return x
}

/** Execute the statement `havoc c ==> R`, where c is a conditional expression and
 * R is any non-quantified resource (field, predicate, or wand).
 *
 * Evaluates the necessary expressions, then calls necessary helper function depending
 * on if our heap contains quantified or non-quantified permissions.
 */
func (h *HavocSupporterT) ExecHavoc(havoc *silver.Quasihavoc,
	v Verifier,
	s *State,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	pve := silver.Errors.QuasihavocFailed(havoc)

	// If there is no havoc condition, use True as the condition
	var lhsExpr silver.Exp
	if lhs, ok := havoc.Lhs().Unpack(); ok {
		lhsExpr = lhs
	} else {
		lhsExpr = silver.NewTrueLit(havoc.Pos(), silver.NoInfo, silver.NoTrafos)
	}

	return Evaluator.Eval(s, lhsExpr, pve, v, analysisInfos,
		func(s0 *State, lhsTerm Term, _ rt.Option[silver.Exp], v0 Verifier) VerificationResult {
			return Evaluator.Evals(s0, havoc.Exp().ArgsP(s0.Program()), func(silver.Exp) silver.PartialVerificationError { return pve }, v0, analysisInfos,
				func(s1 *State, tRcvrs []Term, _ rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
					resource := havoc.Exp().Res(s1.Program())

					// Call the havoc helper function, which returns a new heap, which is
					// partially havocked. Since we are executing a Havoc statement, we wrap
					// the HavocHelperData inside of a HavocOneData case (as opposed to HavocAllData).
					condInfo := HavocHelperData(NewHavocOneData(tRcvrs))
					newHeap := v1.HeapSupporter().HavocResource(s1, lhsTerm, resource, condInfo, v1, analysisInfos)

					return Q(s1.Copy(func(c *StateFields) { c.h = newHeap }), v1)
				})
		})
}

/** Execute the statement `havocall z: T :: c(z) ==> R(e1(z), ..., en(z))`. There may be more than one
 * quantified variable. c(z) is a conditional expression, and R(z) is a non-quantified
 * resource. Like execHavoc, this function evaluates the expressions, and then calls
 * the necessary helper function depending on if there are quantified or non-quantified
 * permissions in our heap.
 *
 * Let e map z --> (e1, ..., en). Like with quantified permissions, we require that e is injective.
 * After we evaluate all expressions, we must
 * 1. Verify that e is injective (fail otherwise)
 * 2. Axiomatize the inverse function e'. We use helper functions from quantified resources.
 */
func (h *HavocSupporterT) ExecHavocall(havocall *silver.Quasihavocall,
	v Verifier,
	s *State,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	pve := silver.Errors.HavocallFailed(havocall)
	vars := havocall.Vars()
	lhs := havocall.Lhs()
	eRsc := havocall.Exp()
	qid := h.resourceName(s, eRsc)

	// If there is no havoc condition, use True as the condition
	var lhsExpr silver.Exp
	if l, ok := lhs.Unpack(); ok {
		lhsExpr = l
	} else {
		lhsExpr = silver.NewTrueLit(havocall.Pos(), silver.NoInfo, silver.NoTrafos)
	}

	// Use evalQuantified to evaluate the expressions in our Havocall statement.
	// This helper function was intended for evaluating quantified expressions, like forall
	// and exists. However, it is also used for evaluating components of quantified permissions,
	// and does exactly what we want for evaluating components of Havocall. In particular,
	// It evaluates the resource expressions assuming that the condition holds.
	return Evaluator.EvalQuantified(
		s,                           // state
		Forall,                      // quant
		vars,                        // the quantified variables
		[]silver.Exp{lhsExpr},       // the havoc condition. Evaluated and added as a path conditions
		eRsc.ArgsP(s.Program()),      // the arguments to our resource. Evaluated assuming the condition is true
		rt.None[[]*silver.Trigger](), // triggers: none needed for Havocall
		qid,                         // name
		pve,
		v,
		analysisInfos,
		func(s1 *State, tVars []*Var, eVars rt.Option[[]*silver.LocalVarDecl], tConds []Term, condNew rt.Option[[]silver.Exp],
			auxOpt rt.Option[evaluatorQuantifiedAux],
			v1 Verifier) VerificationResult {
			if auxOpt.IsEmpty() {
				return Q(s1, v1)
			}
			aux := auxOpt.Get()
			// case (s1, tVars, eVars, Seq(tCond), _, Some((tArgs, eArgs, Seq(), _, _)), v1):
			if len(tConds) != 1 || len(aux.F3) != 0 {
				panic(rt.NewMatchError(rt.T2[[]Term, evaluatorQuantifiedAux](tConds, aux)))
			}
			// Seq() represents an empty list of Triggers
			// TODO: unnamed arguments are (tAuxGlobal, tAux) and (auxGlobalsExp, auxNonGlobalsExp). How should these be handled?
			tCond := tConds[0]
			tArgs := aux.F1
			eArgs := aux.F2
			resource := eRsc.Res(s1.Program())
			codomainQVars, codomainQVarsExp := h.getCodomainQVars(s1, resource, v1)

			// Verify that the function z --> (e1(z), ..., en(z)) is injective
			receiverInjectivityCheck := QuantifiedChunkSupporter.InjectivityAxiom(
				tVars,        // qvars
				tCond,        // condition
				FullPerm,     // perms
				tArgs,        // arguments
				[]*Trigger{},  // triggers
				qid,          // qidPrefix
				s1.Program()) // program

			v.Decider().Prover().Comment(func() string { return "Check havocall receiver injectivity" })
			notInjectiveReason := silver.NewQuasihavocallNotInjective(havocall)
			comment := "QP receiver injectivity check is well-defined"
			var injectivityDebugExp rt.Option[DebugExp] = rt.None[DebugExp]()
			if h.DebugOn() {
				injectivityDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5(comment, true))
			}
			v.Decider().Assume2(FunctionPreconditionTransformer.Transform(receiverInjectivityCheck, s.Program()), injectivityDebugExp, analysisInfos)
			return v.Decider().Assert(receiverInjectivityCheck, analysisInfos, func(holds bool) VerificationResult {
				if !holds {
					failure := h.Self().(SymbolicExecutionRules).CreateFailure2(pve.DueTo(notInjectiveReason), v, s1, receiverInjectivityCheck, "QP receiver injective")
					h.Self().(SymbolicExecutionRules).RecordFailedAssertion(s1, v, receiverInjectivityCheck,
						optionFlatMapExp(injectivityDebugExp, func(d DebugExp) rt.Option[silver.Exp] { return d.OriginalExp() }),
						optionFlatMapExp(injectivityDebugExp, func(d DebugExp) rt.Option[silver.Exp] { return d.FinalExp() }), analysisInfos)
					if s1.RetryLevel() == 0 && v.ReportFurtherErrors() {
						return failure.Combine(func() VerificationResult { return Q(s1, v1) }, false)
					}
					return failure
				}
				// Generate the inverse axioms
				var additionalInvArgExps rt.Option[[]silver.AbstractLocalVar] = rt.None[[]silver.AbstractLocalVar]()
				if h.DebugOn() {
					additionalInvArgExps = rt.Some([]silver.AbstractLocalVar{})
				}
				inverseFunctions, imagesOfCodomain := QuantifiedChunkSupporter.GetFreshInverseFunctions(
					tVars,                // qvars
					eVars,                // qvarExps
					tCond,                // condition
					tArgs,                // invertibles
					eArgs,                // invertibleExps
					codomainQVars,        // codomainQVars
					codomainQVarsExp,     // codomainQVarExps
					[]*Var{},             // additionalInvArgs: there are no additional quantified vars
					additionalInvArgExps, // additionalInvArgExps
					[]*Var{},             // stateQVars
					rt.None[[]*Trigger](), // userProvidedTriggers
					qid,                  // qidPrefix
					v1)                   // v
				comment := "Definitional axioms for havocall inverse functions"
				v.Decider().Prover().Comment(func() string { return comment })
				var defDebugExp rt.Option[DebugExp] = rt.None[DebugExp]()
				if h.DebugOn() {
					defDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5(comment, true))
				}
				v.Decider().Assume4(rt.Up[Term](inverseFunctions.DefinitionalAxioms()), defDebugExp, false, analysisInfos)

				// Call the havoc helper function, which returns a new heap, which is
				// partially havocked. Since we are executing a Havocall statement, we wrap
				// the HavocHelperData inside of a HavocAllData case.
				condInfo := HavocHelperData(NewHavocallData(inverseFunctions, codomainQVars, imagesOfCodomain))
				newHeap := v1.HeapSupporter().HavocResource(s1, tCond, resource, condInfo, v1, analysisInfos)

				return Q(s1.Copy(func(c *StateFields) { c.h = newHeap }), v1)
			})
		})
}

func (h *HavocSupporterT) resourceName(s *State, resacc silver.ResourceAccess) string {
	switch r := resacc.(type) {
	case *silver.FieldAccess:
		return r.Field().Name()
	case *silver.PredicateAccess:
		return r.PredicateName()
	case *silver.MagicWand:
		return MagicWandIdentifierObj.Apply(r, s.Program()).String()
	}
	panic(rt.NewMatchError(resacc))
}

// getCodomainQVars gets the variables that we must quantify over for each resource type.
func (h *HavocSupporterT) getCodomainQVars(s *State, eRsc silver.Resource, v Verifier) ([]*Var, rt.Option[[]*silver.LocalVarDecl]) {
	var decls rt.Option[[]*silver.LocalVarDecl] = rt.None[[]*silver.LocalVarDecl]()
	if h.DebugOn() {
		decls = rt.Some(s.GetFormalArgDecls(eRsc))
	}
	return s.GetFormalArgVars(eRsc, v), decls
}

// optionFlatMapExp is Scala's Option.flatMap for a DebugExp -> Option[Exp] function.
func optionFlatMapExp(o rt.Option[DebugExp], f func(DebugExp) rt.Option[silver.Exp]) rt.Option[silver.Exp] {
	if d, ok := o.Unpack(); ok {
		return f(d)
	}
	return rt.None[silver.Exp]()
}
