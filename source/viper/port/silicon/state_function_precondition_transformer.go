// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/FunctionPreconditionTransformer.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// FunctionPreconditionTransformerT: object FunctionPreconditionTransformer
//
// Given a term t, returns a new term tr(t) that expresses that all applications of heap-dependent functions are
// well-defined (in particular, that the abstract functions that represent their preconditions hold).
// In general, after checking that t is well-defined, it is sound to assume tr(t).
//
// I.e., given
//
//	fun(e1, ..., en)
//
// where fun is a heap-dependent function with a precondition, it returns
//
//	tr(e1) && ... && tr(en) && fun%precondition(e1, ..., en)
//
// where the tr(ei) terms express that all function applications in the argument terms are well-defined.
//
// For &&, ||, and ==>, the transformation takes into account short-circuit semantics:
// If A && B is well-defined, that means that A is well-defined, and if A is true, then B is well-defined as well.
// Thus, the transformation of A && B is tr(A) && (A ==> tr(B)).
type FunctionPreconditionTransformerT struct{ _ byte;sourcePrecondition *sourceFunctionPreconditionEffects;sourceNativeAccess bool }

var FunctionPreconditionTransformer = &FunctionPreconditionTransformerT{}

// Transform: def transform(t: Term, p: ast.Program): Term
func (x *FunctionPreconditionTransformerT) Transform(t Term, p *silver.Program) Term {
    if x.sourcePrecondition!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionPreconditionTransformer native entry held"})};x.sourceNativeAccess=true;sourceTermNativeGuard(t)
	switch x := t.(type) {
	case Literal:
		return TrueObj
	case *And:
		return AndObj.Apply(
			FunctionPreconditionTransformer.Transform(x.Ts()[0], p),
			ImpliesObj.Apply(rt.Tuple2[Term, Term]{
				F1: x.Ts()[0],
				F2: FunctionPreconditionTransformer.Transform(AndObj.Apply2(x.Ts()[1:]), p),
			}),
		)
	case *Or:
		return AndObj.Apply(
			FunctionPreconditionTransformer.Transform(x.Ts()[0], p),
			ImpliesObj.Apply(rt.Tuple2[Term, Term]{
				F1: NotObj.Apply(x.Ts()[0]),
				F2: FunctionPreconditionTransformer.Transform(OrObj.Apply2(x.Ts()[1:]), p),
			}),
		)
	case *Implies:
		return AndObj.Apply(
			FunctionPreconditionTransformer.Transform(x.P0(), p),
			ImpliesObj.Apply(rt.Tuple2[Term, Term]{
				F1: x.P0(),
				F2: FunctionPreconditionTransformer.Transform(x.P1(), p),
			}),
		)
	case *Ite:
		return AndObj.Apply(
			FunctionPreconditionTransformer.Transform(x.T0(), p),
			IteObj.Apply(rt.Tuple3[Term, Term, Term]{
				F1: x.T0(),
				F2: FunctionPreconditionTransformer.Transform(x.T1(), p),
				F3: FunctionPreconditionTransformer.Transform(x.T2(), p),
			}),
		)
	case *Let:
		bindings := x.Bindings()
		mapped := []Term{}
		for _, e := range bindings.Entries() {
			mapped = append(mapped, FunctionPreconditionTransformer.Transform(e.F2, p))
		}
		return AndObj.Apply(
			AndObj.Apply2(mapped),
			LetObj.Apply(rt.Tuple2[rt.Map[*Var, Term], Term]{F1: bindings, F2: FunctionPreconditionTransformer.Transform(x.Body(), p)}),
		)
	case *Quantification:
		tBody := FunctionPreconditionTransformer.Transform(x.Body(), p)
		if rt.Equal(tBody, TrueObj) {
			return tBody
		}
		// We assume well-definedness for *all* possible values even for existential quantifiers
		// (since that is also what we check).
		return QuantificationObj.Apply6(Forall, x.Vars(), tBody, x.Triggers(), x.Name(), x.IsGlobal(), x.Weight())
	case *App:
		if hdf, ok := x.Applicable().(*HeapDepFun); ok {
			args := x.Args()
			conjuncts := []Term{}
			for _, a := range args {
				conjuncts = append(conjuncts, FunctionPreconditionTransformer.Transform(a, p))
			}
			conjuncts = append(conjuncts, AppObj.Apply2(FunctionSupporter.PreconditionVersion(hdf), args))
			return AndObj.Apply2(conjuncts)
		}
		subs := []Term{}
		for _, s := range t.Subterms() {
			subs = append(subs, FunctionPreconditionTransformer.Transform(s, p))
		}
		return AndObj.Apply2(subs)
	default:
		subs := []Term{}
		for _, s := range x.Subterms() {
			subs = append(subs, FunctionPreconditionTransformer.Transform(s, p))
		}
		return AndObj.Apply2(subs)
	}
}
