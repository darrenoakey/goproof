// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/InverseFunctions.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// InverseFunctionsT is the object InverseFunctions. Its private var counter is the field counter.
type InverseFunctionsT struct {
	counter int
}

// InverseFunctions is the object InverseFunctions.
var InverseFunctions = &InverseFunctionsT{}

// inverseFunctionsSubst builds the Map[LocalVar, Node] of qvars(i).localVar -> repl(i), as in
// `(qvars map (_.localVar) zip repl).toMap`.
func inverseFunctionsSubst(qvars []*LocalVarDecl, repl []*DomainFuncApp) rt.Map[*LocalVar, Node] {
	es := make([]rt.Tuple2[*LocalVar, Node], 0, len(qvars))
	for k, q := range qvars {
		es = append(es, rt.Tuple2[*LocalVar, Node]{F1: q.LocalVar(), F2: repl[k]})
	}
	return rt.MapOf(es...)
}

// inverseFunctionsExps converts Seq[DomainFuncApp] to Seq[Exp].
func inverseFunctionsExps(xs []*DomainFuncApp) []Exp {
	out := make([]Exp, 0, len(xs))
	for _, x := range xs {
		out = append(out, x)
	}
	return out
}

// inverseFunctionsTriggers is `Seq(Trigger(exps)(pos, info, errT))`.
func inverseFunctionsTriggers(exps []Exp, pos Position, info Info, errT ErrorTrafo) []*Trigger {
	return []*Trigger{NewTrigger(exps, pos, info, errT)}
}

// inverseFunctionsConj is `invArgs.tail.foldLeft[Exp](invArgs.head)((cnj, e) => And(cnj, e)(pos, info, errT))`.
func inverseFunctionsConj(xs []Exp, pos Position, info Info, errT ErrorTrafo) Exp {
	tail := rt.Tail(xs)
	return rt.FoldLeft(tail, rt.Head(xs), func(cnj Exp, e Exp) Exp { return NewAnd(cnj, e, pos, info, errT) })
}

// inverseFunctionsExpsOfEq converts Seq[EqCmp] to Seq[Exp].
func inverseFunctionsExpsOfEq(xs []*EqCmp) []Exp {
	out := make([]Exp, 0, len(xs))
	for _, x := range xs {
		out = append(out, x)
	}
	return out
}

// inverseFunctionsReplace is `e.replace(map)` for Exp e.
func inverseFunctionsReplace(e Exp, m rt.Map[*LocalVar, Node]) Exp {
	return rt.As[Exp](Node_Replace2[*LocalVar](e, m))
}

// inverseFunctionsOptReplace is `o.map(_.replace(map))`.
func inverseFunctionsOptReplace(o rt.Option[Exp], m rt.Map[*LocalVar, Node]) rt.Option[Exp] {
	if !o.IsDefined() {
		return rt.None[Exp]()
	}
	return rt.Some(inverseFunctionsReplace(o.Get(), m))
}

// inverseFunctionsLocalVars is `formalArgs map (_.localVar)`.
func inverseFunctionsLocalVars(decls []*LocalVarDecl) []Exp {
	out := make([]Exp, 0, len(decls))
	for _, d := range decls {
		out = append(out, d.LocalVar())
	}
	return out
}

// GetFreshInverse generates new inverse functions when used with QP assertions.
func (i *InverseFunctionsT) GetFreshInverse(f *Forall, program *Program) (rt.Option[rt.Tuple2[[]*DomainFunc, *Domain]], rt.Option[[]*Forall], *Forall) {
	qpa := QuantifiedPermissionAssertion.Unapply(f)
	if !qpa.IsDefined() {
		return rt.None[rt.Tuple2[[]*DomainFunc, *Domain]](), rt.None[[]*Forall](), f
	}
	forall, cond, acc := qpa.Get().F1, qpa.Get().F2, qpa.Get().F3

	domName := fmt.Sprintf("Inverse_%d", i.counter)
	info := forall.Info()
	pos := forall.Pos()
	errT := forall.ErrT()

	switch a := acc.(type) {
	case *FieldAccessPredicate:
		fap := a
		fapLoc := rt.As[*FieldAccess](fap.Loc())
		qvars := forall.Variables()
		r := NewLocalVarDecl("r", Ref, NoPosition, NoInfo, NoTrafos)
		var invs []*DomainFunc
		for _, qvar := range qvars {
			inv := NewDomainFunc(fmt.Sprintf("inv_%d", i.counter), []AnyLocalVarDecl{r}, qvar.Typ(), false, rt.None[string](), pos, info, domName, errT)
			i.counter++
			invs = append(invs, inv)
		}
		var invsOfR []*DomainFuncApp
		for _, inv := range invs {
			invsOfR = append(invsOfR, DomainFuncAppObj.Apply(inv, []Exp{r.LocalVar()}, rt.MapOf[*TypeVar, Type](), pos, info, errT))
		}
		var equalities Exp = NewTrueLit(NoPosition, NoInfo, NoTrafos)
		for k := range invs {
			eq := NewEqCmp(DomainFuncAppObj.Apply(invs[k], []Exp{fapLoc.Rcv()}, rt.MapOf[*TypeVar, Type](), pos, info, errT), qvars[k].LocalVar(), pos, info, errT)
			equalities = NewAnd(equalities, eq, pos, info, errT)
		}
		axiom1 := NewForall(qvars, forall.Triggers(), NewImplies(cond, equalities, pos, info, errT), pos, info, errT)
		condReplaced := cond
		rcvReplaced := fapLoc.Rcv()
		permReplaced := fap.PermExp()
		for k := range qvars {
			condReplaced = rt.As[Exp](condReplaced.Replace(qvars[k].LocalVar(), invsOfR[k]))
			rcvReplaced = rt.As[Exp](rcvReplaced.Replace(qvars[k].LocalVar(), invsOfR[k]))
			permReplaced = permReplaced.Map(func(p Exp) Exp { return rt.As[Exp](p.Replace(qvars[k].LocalVar(), invsOfR[k])) })
		}
		axiom2 := NewForall([]*LocalVarDecl{r}, inverseFunctionsTriggers(inverseFunctionsExps(invsOfR), pos, info, errT), NewImplies(condReplaced, NewEqCmp(rcvReplaced, r.LocalVar(), pos, info, errT), pos, info, errT), pos, info, errT)
		acc1 := NewFieldAccessPredicate(NewFieldAccess(r.LocalVar(), fapLoc.Field(), NoPosition, NoInfo, NoTrafos), permReplaced, NoPosition, NoInfo, NoTrafos)
		forall1 := NewForall([]*LocalVarDecl{r}, inverseFunctionsTriggers(inverseFunctionsExps(invsOfR), NoPosition, NoInfo, NoTrafos), NewImplies(condReplaced, acc1, pos, info, errT), pos, info, errT)
		domain := NewDomain(domName, invs, []DomainAxiom{}, []*TypeVar{}, rt.None[rt.Map[string, string]](), pos, info, errT)
		return rt.Some(rt.Tuple2[[]*DomainFunc, *Domain]{F1: invs, F2: domain}), rt.Some([]*Forall{axiom1, axiom2}), forall1

	case *PredicateAccessPredicate:
		pap := a
		papLoc := rt.As[*PredicateAccess](pap.Loc())
		qvars := forall.Variables()
		pred := rt.As[*Predicate](papLoc.Loc(program))
		formalArgs := rt.CastSeq[*LocalVarDecl](pred.FormalArgs())
		var invs []*DomainFunc
		for k, v := range qvars {
			invs = append(invs, NewDomainFunc(fmt.Sprintf("inv_%d_%d", i.counter, k), rt.Up[AnyLocalVarDecl](formalArgs), v.Typ(), false, rt.None[string](), pos, info, domName, errT))
		}
		i.counter++
		var invsOfFormalArgs []*DomainFuncApp
		for _, inv := range invs {
			invsOfFormalArgs = append(invsOfFormalArgs, DomainFuncAppObj.Apply(inv, inverseFunctionsLocalVars(formalArgs), rt.MapOf[*TypeVar, Type](), pos, info, errT))
		}
		var invArgs []*EqCmp
		for k, inv := range invs {
			invArgs = append(invArgs, NewEqCmp(DomainFuncAppObj.Apply(inv, papLoc.Args2(), rt.MapOf[*TypeVar, Type](), pos, info, errT), qvars[k].LocalVar(), pos, info, errT))
		}
		qvarsToInv := inverseFunctionsSubst(qvars, invsOfFormalArgs)
		var invArgs1 []Exp
		for k, a := range papLoc.Args2() {
			invArgs1 = append(invArgs1, NewEqCmp(inverseFunctionsReplace(a, qvarsToInv), formalArgs[k].LocalVar(), pos, info, errT))
		}
		invArgsConj := inverseFunctionsConj(invArgs1, pos, info, errT)

		axiom1 := NewForall(qvars, forall.Triggers(), NewImplies(cond, inverseFunctionsConj(inverseFunctionsExpsOfEq(invArgs), pos, info, errT), pos, info, errT), pos, info, errT)
		axiom2 := NewForall(formalArgs, inverseFunctionsTriggers(inverseFunctionsExps(invsOfFormalArgs), pos, info, errT), NewImplies(inverseFunctionsReplace(cond, qvarsToInv), invArgsConj, pos, info, errT), pos, info, errT)

		cond1 := inverseFunctionsReplace(cond, qvarsToInv)
		acc1 := NewPredicateAccessPredicate(NewPredicateAccess(inverseFunctionsLocalVars(formalArgs), pred.Name(), pos, info, errT), inverseFunctionsOptReplace(pap.PermExp(), qvarsToInv), pos, info, errT)
		forall1 := NewForall(formalArgs, inverseFunctionsTriggers(inverseFunctionsExps(invsOfFormalArgs), pos, info, errT), NewImplies(cond1, acc1, pos, info, errT), pos, info, errT)

		domain := NewDomain(domName, invs, []DomainAxiom{}, []*TypeVar{}, rt.None[rt.Map[string, string]](), pos, info, errT)
		return rt.Some(rt.Tuple2[[]*DomainFunc, *Domain]{F1: invs, F2: domain}), rt.Some([]*Forall{axiom1, axiom2}), forall1

	case *MagicWand:
		wand := a
		qvars := forall.Variables()
		bodyVars := wand.SubexpressionsToEvaluate(program)
		var formalArgs []*LocalVarDecl
		for k := range bodyVars {
			formalArgs = append(formalArgs, NewLocalVarDecl(fmt.Sprintf("x%d", k), bodyVars[k].Typ(), pos, info, errT))
		}

		var invs []*DomainFunc
		for k, v := range qvars {
			invs = append(invs, NewDomainFunc(fmt.Sprintf("inv_%d_%d", i.counter, k), rt.Up[AnyLocalVarDecl](formalArgs), v.Typ(), false, rt.None[string](), pos, info, domName, errT))
		}
		i.counter++
		var invsOfFormalArgs []*DomainFuncApp
		for _, inv := range invs {
			invsOfFormalArgs = append(invsOfFormalArgs, DomainFuncAppObj.Apply(inv, inverseFunctionsLocalVars(formalArgs), rt.MapOf[*TypeVar, Type](), pos, info, errT))
		}
		var invArgs []*EqCmp
		for k, inv := range invs {
			invArgs = append(invArgs, NewEqCmp(DomainFuncAppObj.Apply(inv, bodyVars, rt.MapOf[*TypeVar, Type](), pos, info, errT), qvars[k].LocalVar(), NoPosition, NoInfo, NoTrafos))
		}
		qvarsToInv := inverseFunctionsSubst(qvars, invsOfFormalArgs)
		var invArgs1 []Exp
		for k, a := range bodyVars {
			invArgs1 = append(invArgs1, NewEqCmp(inverseFunctionsReplace(a, qvarsToInv), formalArgs[k].LocalVar(), pos, info, errT))
		}
		invArgsConj := inverseFunctionsConj(invArgs1, pos, info, errT)

		axiom1 := NewForall(qvars, forall.Triggers(), NewImplies(cond, inverseFunctionsConj(inverseFunctionsExpsOfEq(invArgs), pos, info, errT), pos, info, errT), pos, info, errT)
		axiom2 := NewForall(formalArgs, inverseFunctionsTriggers(inverseFunctionsExps(invsOfFormalArgs), pos, info, errT), NewImplies(inverseFunctionsReplace(cond, qvarsToInv), invArgsConj, pos, info, errT), pos, info, errT)

		cond1 := inverseFunctionsReplace(cond, qvarsToInv)
		wandMap := rt.MapOf(zipExpsNodes(bodyVars, inverseFunctionsLocalVars(formalArgs))...)
		acc1 := rt.As[Exp](Node_Replace2[Exp](wand, wandMap))
		forall1 := NewForall(formalArgs, inverseFunctionsTriggers(inverseFunctionsExps(invsOfFormalArgs), pos, info, errT), NewImplies(cond1, acc1, pos, info, errT), pos, info, errT)

		domain := NewDomain(domName, invs, []DomainAxiom{}, []*TypeVar{}, rt.None[rt.Map[string, string]](), pos, info, errT)
		return rt.Some(rt.Tuple2[[]*DomainFunc, *Domain]{F1: invs, F2: domain}), rt.Some([]*Forall{axiom1, axiom2}), forall1
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("found yet unsupported resource: %s", rt.Str(acc))))
}

// zipExpsNodes is `(bodyVars zip (formalArgs map (_.localVar))).toMap` for Map[Exp, Node].
func zipExpsNodes(keys []Exp, vals []Exp) []rt.Tuple2[Exp, Node] {
	out := make([]rt.Tuple2[Exp, Node], 0, len(keys))
	for k := range keys {
		out = append(out, rt.Tuple2[Exp, Node]{F1: keys[k], F2: vals[k]})
	}
	return out
}
