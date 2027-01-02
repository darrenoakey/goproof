// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/ImpureAssumeRewriter.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// ImpureAssumeRewriterT is the Viper-to-Viper translation of impure assume statements into pure assumes: an assume of the form
//
//	assume acc(x.f, p) && acc(y.f, p)
//
// is transformed into
//
//	perm(x.f) >= p && perm(y.f) >= assume_helper_0(x == y, p, p)
//
// where assume_helper_0 is a domain function of a synthetic domain introduced by this rewriter.
// The function is a conditional sum of permissions, where the condition is the first argument:
//
//	assume_helper_0(x == y, p, p) == p + (x == y ? p : none)
//
// If there are more conjunctions in the impure source assume statement, additional functions are
// generated to account for the semantics of the separating conjunction.
type ImpureAssumeRewriterT struct {
	domainName string
	funcs      []*DomainFunc
	axioms     []DomainAxiom
	inverses   []*DomainFunc
	domains    []*Domain
    sourceState *sourceImpureAssumeState
}

var ImpureAssumeRewriter = &ImpureAssumeRewriterT{domainName: "__ns__impure_assume_rewriter"}

// impureAssumeFrame is the Scala tuple ((Exp, Seq[Exp]), Exp).
type impureAssumeFrame = rt.Tuple2[rt.Tuple2[Exp, []Exp], Exp]

func (o *ImpureAssumeRewriterT) DomainName() string { return o.domainName }

func (o *ImpureAssumeRewriterT) placeholderVar[S any](suffix S, typ Type) *LocalVar {
	return NewLocalVar(fmt.Sprintf("__iar__dummy%s", rt.Str(suffix)), typ, NoPosition, NoInfo, NoTrafos)
}
func (o *ImpureAssumeRewriterT) placeholderVar2(typ Type) *LocalVar {
	return o.placeholderVar("", typ)
}

func (o *ImpureAssumeRewriterT) Rewrite(exp Exp, program *Program) Exp {
	collCont := rt.NewMutMap[Resource, []impureAssumeFrame]()

	// Rewrites assume statements:
	//   assume statements are rewritten using
	// Context: Pair of condition and variable to replace in the condition as well as the
	// permission amount

	// TODO: Instead of actively doing nothing if inside a wand, the strategy simply shouldn't recurse into magic wands.
	//       I believe there is a way of defining into which nodes to recurse.

	type nodeCtx = rt.Tuple2[Node, *ContextC[Node, Exp]]
	isInsideWand := func(c *ContextC[Node, Exp]) bool {
		return rt.FoldLeft(c.AncestorList(), false, func(b bool, n Node) bool {
			_, isWand := n.(*MagicWand)
			return b || isWand
		})
	}
	noFrames := func() []impureAssumeFrame { return nil }

	strat := ViperStrategyObj.Context(func(nc nodeCtx) (nodeCtx, bool) {
		c := nc.F2
		switch n := nc.F1.(type) {
		case *Implies:
			return rt.T2[Node](n, c.UpdateContext(NewAnd(c.C(), n.Left(), NoPosition, NoInfo, NoTrafos))), true
		case *FieldAccessPredicate:
			fap := n
			loc := rt.As[*FieldAccess](fap.Loc())
			insideWand := isInsideWand(c)
			dummyVar := o.placeholderVar2(Ref)
			newCtxFrame := rt.T2(rt.T2[Exp, []Exp](NewAnd(c.C(), NewEqCmp(loc.Rcv(), dummyVar, NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos), []Exp{dummyVar}), fap.Perm())
			oldCtxFrames := collCont.GetOrElse(loc.Field(), noFrames)
			collCont.Put(loc.Field(), rt.Append(oldCtxFrames, newCtxFrame))
			if !insideWand {
				cp := NewCurrentPerm(loc, fap.Pos(), fap.Info(), fap.ErrT())
				p := o.GeneratePermUsingFunc(oldCtxFrames, []Exp{loc.Rcv()}, fap.Perm(), cp, rt.None[Exp]())
				return rt.T2[Node](p, c), true
			}
			return rt.T2[Node](fap, c), true
		case *PredicateAccessPredicate:
			pred := n
			loc := rt.As[*PredicateAccess](pred.Loc())
			insideWand := isInsideWand(c)
			dummyVars := make([]Exp, len(loc.Args2()))
			for i := range dummyVars {
				dummyVars[i] = o.placeholderVar(i, rt.As[*Predicate](loc.Loc(program)).FormalArgs()[i].Typ())
			}
			eqs := rt.Map1(rt.Zip(loc.Args2(), dummyVars), func(a rt.Tuple2[Exp, Exp]) Exp {
				return NewEqCmp(a.F1, a.F2, NoPosition, NoInfo, NoTrafos)
			})
			var cond Exp
			if len(eqs) == 0 {
				cond = NewTrueLit(NoPosition, NoInfo, NoTrafos)
			} else {
				cond = rt.FoldLeft(rt.Tail(eqs), rt.Head(eqs), func(a Exp, e Exp) Exp {
					return NewAnd(a, e, NoPosition, NoInfo, NoTrafos)
				})
			}
			newCtxFrame := rt.T2(rt.T2[Exp, []Exp](NewAnd(c.C(), cond, NoPosition, NoInfo, NoTrafos), dummyVars), pred.Perm())
			oldCtxFrames := collCont.GetOrElse(loc.Loc(program), noFrames)
			collCont.Put(loc.Loc(program), rt.Append(oldCtxFrames, newCtxFrame))
            // Source !insideWand && c.parentOption.fold(...):
            // do not ask the parent context if the left guard is false.
            if !insideWand && c.ParentOption().Forall(func(p Node) bool {
                _,isUnfolding:=p.(*Unfolding)
                return !isUnfolding
            }) {
				cp := NewCurrentPerm(loc, pred.Pos(), pred.Info(), pred.ErrT())
				p := o.GeneratePermUsingFunc(oldCtxFrames, loc.Args2(), pred.Perm(), cp, rt.None[Exp]())
				return rt.T2[Node](p, c), true
			}
			return rt.T2[Node](pred, c), true
		}
		return nodeCtx{}, false
	}, Exp(NewTrueLit(NoPosition, NoInfo, NoTrafos)), Traverse.TopDown())

	return rt.As[Exp](strat.Execute(exp))
}

func (o *ImpureAssumeRewriterT) RewriteInhale(inhale *Inhale) Stmt {
	var exps []Exp
	switch e := inhale.Exp().(type) {
	case *And:
		exps = o.Split(e)
	default:
		exps = []Exp{e}
	}

	//    var seq: Seq[Inhale] = Seq()
	//    for (e <- exps) {
	//      seq = seq :+ Inhale(e)(e.pos, e.info, e.errT)
	//    }
	//    val seq: Seq[Inhale] = exps.map(e => Inhale(e)(e.pos, e.info, e.errT))
	//
	//    val seqn = Seqn(seq, Seq())(inhale.pos, inhale.info, inhale.errT)
	//    seqn

	return NewSeqn(
		rt.Map1(exps, func(e Exp) Stmt { return NewInhale(e, e.Pos(), e.Info(), e.ErrT()) }),
		nil,
		inhale.Pos(), inhale.Info(), inhale.ErrT())
}

func (o *ImpureAssumeRewriterT) Split(exp Exp) []Exp {
	switch e := exp.(type) {
	case *And:
		return rt.Concat(o.Split(e.Left()), o.Split(e.Right()))
	default:
		return []Exp{e}
	}
}

// GeneratePermUsingFunc generates the rewritten perm expressions using domain functions. The expressions are of the form perm(res) >= func
// with func being a helper function. Which helper function to use depends on the size of the conjunction to rewrite,
// the bigger the conjuction, the more possibilities for aliasing there are.
//
//   - context: context from the rewriter for the current resource
//   - rcv: arguments of the resource for the expression that is currently being rewritten
//   - perm: permission amount added to the resource by the expression that is being rewritten
//   - permLoc: perm expression for the rewritten expression
//   - cond: condition used by QPs to determine if a given QP assertion provides permission to some location
//
// It returns the rewritten perm expression that replaces the impure assume statement.
func (o *ImpureAssumeRewriterT) GeneratePermUsingFunc(context []rt.Tuple2[rt.Tuple2[Exp, []Exp], Exp], rcv []Exp, perm Exp, permLoc *CurrentPerm, cond rt.Option[Exp]) Exp {
	rt.Assert(rt.Forall(context, func(c impureAssumeFrame) bool { return len(c.F1.F2) == len(rcv) }), nil)

	contextWithoutRcv := context

	conds := rt.Map1(
		rt.Map1(contextWithoutRcv, func(c impureAssumeFrame) Exp {
			return rt.As[Exp](Node_Replace2(c.F1.F1, rt.MapOf(rt.Zip(c.F1.F2, rt.Up[Node](rcv))...)))
		}),
		func(e Exp) Exp { return Simplifier.Simplify(e, false) })

	if len(context) == 0 {
		rt.Assert(len(conds) == 0, nil)
		rt.Assert(cond.IsEmpty(), nil)

		return NewPermGeCmp(permLoc, perm, NoPosition, NoInfo, NoTrafos)
	}
	perms := rt.Append(rt.Map1(contextWithoutRcv, func(c impureAssumeFrame) Exp { return c.F2 }), perm)

	if len(o.funcs) <= len(contextWithoutRcv)-1 {
		fun, ax := o.GenerateFunc(len(o.funcs) + 1)
		o.funcs = rt.Append(o.funcs, fun)
		o.axioms = rt.Append(o.axioms, ax)
	}

	func_ := o.funcs[len(contextWithoutRcv)-1]
	funcApp := DomainFuncAppObj.Apply(func_, rt.Concat(conds, perms), rt.EmptyMap[*TypeVar, Type](), NoPosition, NoInfo, NoTrafos)

	return NewPermGeCmp(permLoc, funcApp, NoPosition, NoInfo, NoTrafos)
}

// GenerateFunc generates the helper functions used to rewrite the assume statements.
// Every helper function is of the form p + (c1 ? p1 : none) + (c2 ? p2 : none) + ...
// The size of the helper function (i.e. how many conditional sums there are) depends on the size of an assumed conjunction
// that is being rewritten.
//
// numOfConds is the number of conditional sums in this helper function.
// It returns the new domain function as well as the axiom defining the value of the function.
func (o *ImpureAssumeRewriterT) GenerateFunc(numOfConds int) (*DomainFunc, DomainAxiom) {
	name := fmt.Sprintf("__iar__assume_helper_%d", numOfConds)

	var conds []*LocalVar
	var perms []*LocalVar
	var cDecls []*LocalVarDecl
	pDecls := []*LocalVarDecl{NewLocalVarDecl("p_0", Perm, NoPosition, NoInfo, NoTrafos)}

	for i := 0; i < numOfConds; i++ {
		cDecls = rt.Prepend(NewLocalVarDecl(fmt.Sprintf("c_%d", i+1), Bool, NoPosition, NoInfo, NoTrafos), cDecls)
		if i < numOfConds {
			conds = rt.Append(conds, NewLocalVar(fmt.Sprintf("c_%d", i+1), Bool, NoPosition, NoInfo, NoTrafos))
		}
	}

	for i := 0; i < numOfConds; i++ {
		pDecls = rt.Prepend(NewLocalVarDecl(fmt.Sprintf("p_%d", i+1), Perm, NoPosition, NoInfo, NoTrafos), pDecls)
		if i < numOfConds {
			perms = rt.Append(perms, NewLocalVar(fmt.Sprintf("p_%d", i+1), Perm, NoPosition, NoInfo, NoTrafos))
		}
	}

	formalArgs := rt.Concat(cDecls, pDecls)

	condsWithPerm := rt.Zip(conds, perms)
	condExps := rt.Map1(condsWithPerm, func(cp rt.Tuple2[*LocalVar, *LocalVar]) *CondExp {
		return NewCondExp(cp.F1, cp.F2, NewNoPerm(NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
	})

	body := rt.FoldLeft(condExps, Exp(NewLocalVar("p_0", Perm, NoPosition, NoInfo, NoTrafos)), func(p Exp, c *CondExp) Exp {
		return NewPermAdd(p, c, NoPosition, NoInfo, NoTrafos)
	})

	fun := NewDomainFunc(name, rt.Up[AnyLocalVarDecl](formalArgs), Perm, false, rt.None[string](), NoPosition, NoInfo, o.domainName, NoTrafos)
	app := func() Exp {
		args := rt.Map1(formalArgs, func(d *LocalVarDecl) Exp { return d.LocalVar() })
		return DomainFuncAppObj.Apply(fun, args, rt.EmptyMap[*TypeVar, Type](), NoPosition, NoInfo, NoTrafos)
	}
	ax := NewForall(formalArgs,
		[]*Trigger{NewTrigger([]Exp{app()}, NoPosition, NoInfo, NoTrafos)},
		NewEqCmp(app(), body, NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
	dax := NewNamedDomainAxiom(name+"_axiom", ax, NoPosition, NoInfo, o.domainName, NoTrafos)

	return fun, dax
}

func (o *ImpureAssumeRewriterT) RewriteQPs(exp Exp, program *Program) Exp {
	switch forall := exp.(type) {
	case *Forall:
		optInvs, optAxs, forall1 := InverseFunctions.GetFreshInverse(forall, program)
		invsDomain, hasInvs := optInvs.Unpack()
		axs, hasAxs := optAxs.Unpack()
		if hasInvs && hasAxs {
			o.inverses = rt.Concat(o.inverses, invsDomain.F1)
			o.domains = rt.Append(o.domains, invsDomain.F2)
			ax := rt.FoldLeft(rt.Tail(axs), Exp(rt.Head(axs)), func(e Exp, f *Forall) Exp {
				return NewAnd(e, f, NoPosition, NoInfo, NoTrafos)
			})
			return NewAnd(ax, forall1, NoPosition, NoInfo, NoTrafos)
		}
		return forall
	default:
        // Source exp.subExps zip (exp.subExps map ...): retain the
        // original left sequence before evaluating the right mapping.
        originals:=exp.SubExps()
        rewritten:=rt.Map1(exp.SubExps(),func(e Exp) Node{return o.RewriteQPs(e,program)})
        return rt.As[Exp](Node_Replace2(exp,rt.MapOf(rt.Zip(originals,rewritten)...)))
	}
}

// RewriteAssumes rewrites assumes in 3 stages: first transforms all QPs using inverse functions,
// secondly transforms all the assumes using the generated helper functions,
// then adds the used functions to the program.
func (o *ImpureAssumeRewriterT) RewriteAssumes(p *Program) *Program {
    if ScopedSourceProgramMarked(p){
        out,known:=o.sourceRewriteAssumePasses(p,sourceImpureAssumeRules{
            qps:sourceImpureAssumeQPsRule,
            assume:func(a *Assume,original *Program,state *sourceImpureAssumeState)(Node,bool){
                return o.sourceAssumeSecondRule(a,original,state,sourceAssumeSimplifier)
            },
        })
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual selected source ImpureAssumeRewriter passes"})}
        return out
    }
	o.funcs = nil
	o.axioms = nil
	o.inverses = nil
	o.domains = nil

	pInvs := rt.As[*Program](ViperStrategyObj.Slim(func(n Node) (Node, bool) {
		if a, ok := n.(*Assume); ok {
			return a.Replace(a.Exp(), o.RewriteQPs(a.Exp(), p)), true
		}
		return nil, false
	}, Traverse.TopDown()).Execute(p))

	pAssume := rt.As[*Program](ViperStrategyObj.Slim(func(n Node) (Node, bool) {
		if a, ok := n.(*Assume); ok {
			return o.RewriteInhale(NewInhale(o.Rewrite(a.Exp(), pInvs), a.Pos(), a.Info(), a.ErrT())), true
		}
		return nil, false
	}, Traverse.TopDown()).Execute(pInvs))

	if len(o.funcs) == 0 && len(o.domains) == 0 {
		return pAssume
	}
	return rt.As[*Program](ViperStrategyObj.Slim(func(n Node) (Node, bool) {
		if p, ok := n.(*Program); ok {
			assumeDomain := NewDomain(o.domainName, o.funcs, o.axioms, nil, rt.None[rt.Map[string, string]](), NoPosition, Synthesized, NoTrafos)

			return NewProgram(rt.Append(rt.Concat(p.Domains(), o.domains), assumeDomain), p.Fields(), p.Functions(), p.Predicates(), p.Methods(), p.Extensions(), p.Pos(), p.Info(), p.ErrT()), true
		}
		return nil, false
	}, Traverse.TopDown()).Execute(pAssume))
}
