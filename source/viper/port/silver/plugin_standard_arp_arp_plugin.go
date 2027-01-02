// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/arp/ARPPlugin.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
)

// ARPPlugin is the class ARPPlugin(reporter, logger, config, fp: FastParser) extends SilverPlugin with ParserPluginTemplate:
// adds support for abstract read permissions (ARPs), written `rd`, as introduced in
// "Implementing Abstract Read Permissions in Viper" (Benjamin Schmid, BSc report, ETH Zurich, 2018).
//
// This plugin implements only the simple encoding described there: `rd` stands for some unknown positive
// permission amount that is chosen anew for every method call and every loop, and is smaller than every
// positive permission amount the caller holds for the locations the callee (or loop) reads with `rd`.
// The encoding is:
//   - Every method that uses `rd` gets an additional parameter of type Perm that replaces `rd` in its contract and
//     body, and the precondition `none < rd && rd < write`.
//   - At a call to such a method, a fresh variable `call_rd` is introduced, and for every `acc(e, rd)` in the callee's
//     precondition, we assume `none < perm(e) ==> call_rd < perm(e)` (under the conditions under which the access
//     predicate is required). `call_rd` is then passed as the additional argument. Unfolding- and asserting-expressions
//     with `rd`, e.g., in `requires acc(P(x), rd) && unfolding acc(P(x), rd) in x.f > 0`, do not transfer permissions
//     and need no such assumption (see rdConstraint).
//   - Loops are handled like calls, where `rd` in the loop invariant and body refers to the loop's own amount.
//
// The plugin reports an error if `rd` is used in a way this encoding does not support, namely anywhere except
// directly as the permission amount of a field or predicate access predicate (or unfolding-expression) inside a
// method (e.g., in functions, predicates, magic wands, or arithmetic permission expressions such as `1/2 - rd`).
//
// The plugin is not enabled by default; use `--plugin viper.silver.plugin.standard.arp.ARPPlugin`.
type ARPPlugin struct {
	SilverPluginBase
	ParserPluginTemplateBase
	fp *FastParser
}

func NewARPPlugin(reporter Reporter, logger *logging.Logger, config SilFrontendConfig, fp *FastParser) *ARPPlugin {
	x := &ARPPlugin{fp: fp}
	x.InitSelf(x)
	return x
}

// RdPerm is def rdPerm[$: P]: P[PRdPerm] = P(P(PRdKeyword) map (PRdPerm(_) _)).pos: parser for `rd`.
func (x *ARPPlugin) RdPerm() fastparse.P[*PRdPerm] {
	b := x.fp.Base()
	return b.posRule("rdPerm", func() fastparse.P[PosFunc[*PRdPerm]] {
		return fastparse.Map(fastparse.Def("rdPerm", func() fastparse.P[*PReserved] { return b.reservedKw(PRdKeyword) }), func(k *PReserved) PosFunc[*PRdPerm] {
			return func(pos Pos) *PRdPerm { return NewPRdPerm(k, pos) }
		})
	})
}

// BeforeParse is override def beforeParse(input: String, isImported: Boolean): String.
func (x *ARPPlugin) BeforeParse(input string, isImported bool) string {
	x.fp.ParserExtension().AddNewKeywords(rt.SetOf[PKeyword](PRdKeyword))
	x.fp.ParserExtension().AddNewExpAtStart(fastparse.Map(x.RdPerm(), func(e *PRdPerm) PExp { return e }))
	return input
}

// BeforeVerify is override def beforeVerify(input: Program): Program.
func (x *ARPPlugin) BeforeVerify(input *Program) *Program {
	if !Node_ExistsDefined(input, func(n Node) (struct{}, bool) {
		_, ok := n.(*RdPerm)
		return struct{}{}, ok
	}) {
		return input
	}

	errorCountBefore := len(x.Errors())
	x.checkSupported(input)
	if len(x.Errors()) > errorCountBefore {
		return input
	}

	usedNames := rt.SetOf(Node_DeepCollect(input, func(n Node) (string, bool) {
		switch v := n.(type) {
		case Declaration:
			return v.Name(), true
		case *LocalVar:
			return v.Name(), true
		}
		return "", false
	})...)
	names := NewFreshNames(usedNames)

	// The name of the additional parameter of each method that uses rd.
	rdParams := rt.MapFromSeq(rt.FlatMap(input.Methods(), func(m *Method) []rt.Tuple2[string, string] {
		if Node_ExistsDefined(m, func(n Node) (struct{}, bool) {
			_, ok := n.(*RdPerm)
			return struct{}{}, ok
		}) {
			return []rt.Tuple2[string, string]{rt.T2[string, string](m.Name(), names.Fresh(fmt.Sprintf("%s_rd", m.Name())))}
		}
		return nil
	}))

	newMethods := rt.Map1(input.Methods(), func(m *Method) *Method {
		if rdName, ok := rdParams.Lookup(m.Name()); ok {
			rd := NewLocalVar(rdName, Perm, m.Pos(), NoInfo, NoTrafos)
			var body rt.Option[*Seqn]
			if m.Body().IsDefined() {
				body = rt.Some(x.transformBody(input, m.Body().Get(), rt.Some(rd), rdParams, names))
			}
			return NewMethod(m.Name(),
				rt.Append(rt.CastSeq[*LocalVarDecl](m.FormalArgs()), NewLocalVarDecl(rdName, Perm, m.Pos(), NoInfo, NoTrafos)),
				m.FormalReturns(),
				append([]Exp{x.rdBounds(rd)}, rt.Map1(m.Pres(), func(pre Exp) Exp { return x.replaceRd(pre, rd) })...),
				rt.Map1(m.Posts(), func(post Exp) Exp { return x.replaceRd(post, rd) }),
				body, m.Pos(), m.Info(), m.ErrT())
		}
		var body rt.Option[*Seqn]
		if m.Body().IsDefined() {
			body = rt.Some(x.transformBody(input, m.Body().Get(), rt.None[*LocalVar](), rdParams, names))
		}
		return NewMethod(m.Name(), rt.CastSeq[*LocalVarDecl](m.FormalArgs()), m.FormalReturns(), m.Pres(), m.Posts(), body, m.Pos(), m.Info(), m.ErrT())
	})

	return NewProgram(input.Domains(), input.Fields(), input.Functions(), input.Predicates(), newMethods, input.Extensions(), input.Pos(), input.Info(), input.ErrT())
}

// checkSupported is private def checkSupported(input: Program): Unit: reports an error for every use of `rd` that is not supported by the simple encoding.
func (x *ARPPlugin) checkSupported(input *Program) {
	report := func(r *RdPerm, msg string) {
		x.ReportError(NewConsistencyError(fmt.Sprintf("Unsupported use of abstract read permission rd: %s", msg), r.Pos()))
	}
	rdIn := func(n Node) []*RdPerm {
		return Node_DeepCollect(n, func(node Node) (*RdPerm, bool) {
			r, ok := node.(*RdPerm)
			return r, ok
		})
	}
	for _, member := range input.Members() {
		if m, ok := member.(*Method); ok {
			// rd inside magic wands (also in package and apply statements)
			for _, w := range Node_DeepCollect(m, func(node Node) (*MagicWand, bool) {
				wand, ok := node.(*MagicWand)
				return wand, ok
			}) {
				for _, r := range rdIn(w) {
					report(r, "rd cannot be used inside magic wands.")
				}
			}
			// rd anywhere except directly as the permission amount of an access predicate
			for _, r := range x.misplacedRd(m) {
				report(r, "rd can only be used directly as the permission amount of an access predicate, e.g., acc(x.f, rd).")
			}
		} else {
			for _, r := range rdIn(member) {
				report(r, "rd can only be used in methods, not in functions, predicates, or domains.")
			}
		}
	}
}

// isRd is private def isRd(e: Exp): Boolean = e.isInstanceOf[RdPerm].
func (x *ARPPlugin) isRd(e Exp) bool {
	_, ok := e.(*RdPerm)
	return ok
}

// misplacedRd is private def misplacedRd(n: Node): Seq[RdPerm]: all occurrences of `rd` in `n` that are not directly the permission amount of an access predicate.
func (x *ARPPlugin) misplacedRd(n Node) []*RdPerm {
	switch v := n.(type) {
	case *FieldAccessPredicate:
		if v.PermExp().IsDefined() && x.isRd(v.PermExp().Get()) {
			return x.misplacedRd(v.Loc())
		}
	case *PredicateAccessPredicate:
		if v.PermExp().IsDefined() && x.isRd(v.PermExp().Get()) {
			return x.misplacedRd(v.Loc())
		}
	case *RdPerm:
		return []*RdPerm{v}
	}
	return rt.FlatMap(n.Subnodes(), func(sn Node) []*RdPerm { return x.misplacedRd(sn) })
}

// rdBounds is private def rdBounds(rd: LocalVar): Exp: `none < rd && rd < write`.
func (x *ARPPlugin) rdBounds(rd *LocalVar) Exp {
	return NewAnd(NewPermLtCmp(NewNoPerm(rd.Pos(), NoInfo, NoTrafos), rd, rd.Pos(), NoInfo, NoTrafos), NewPermLtCmp(rd, NewFullPerm(rd.Pos(), NoInfo, NoTrafos), rd.Pos(), NoInfo, NoTrafos), rd.Pos(), NoInfo, NoTrafos)
}

// replaceRd is private def replaceRd[N <: Node](n: N, rd: LocalVar): N.
func (x *ARPPlugin) replaceRd(n Node, rd *LocalVar) Exp {
	return ViperStrategyObj.Slim(func(node Node) (Node, bool) {
		if r, ok := node.(*RdPerm); ok {
			return NewLocalVar(rd.Name(), Perm, r.Pos(), r.Info(), NewNodeTrafo(r)), true
		}
		return nil, false
	}, Traverse.TopDown()).Execute(n).(Exp)
}

// rdConstraint is private def rdConstraint(e: Exp, rd: LocalVar): Option[Exp]:
// the assumption that `rd` is smaller than every positive permission amount currently held for the locations
// that are accessed with `rd` in `e` (under the same conditions), or None if `e` does not contain such accesses.
// `e` is assumed to be exhaled, and contains only supported uses of `rd` (see checkSupported).
//
// Only access predicates that transfer permissions need such an assumption. Since the bodies of unfolding- and
// asserting-expressions are pure, these are exactly the access predicates in the positions handled below. Access
// predicates with `rd` in unfolding- and asserting-expressions need no assumption: since the callee's precondition
// (or the loop invariant) is well-formed for every value of `rd`, the access predicates before them provide the
// required permissions, and exhaling those access predicates succeeds only if the caller holds them.
func (x *ARPPlugin) rdConstraint(e Exp, rd *LocalVar) rt.Option[Exp] {
	var rec func(e Exp) rt.Option[Exp]
	rec = func(e Exp) rt.Option[Exp] {
		switch v := e.(type) {
		case *And:
			lc := rec(v.Left())
			rc := rec(v.Right())
			if lc.IsDefined() && rc.IsDefined() {
				return rt.Some[Exp](NewAnd(lc.Get(), rc.Get(), e.Pos(), e.Info(), NoTrafos))
			}
			if lc.IsDefined() {
				return lc
			}
			return rc
		case *Implies:
			if rc2 := rec(v.Right()); rc2.IsDefined() {
				return rt.Some[Exp](NewImplies(v.Left(), rc2.Get(), e.Pos(), e.Info(), NoTrafos))
			}
			return rt.None[Exp]()
		case *CondExp:
			tc := rec(v.Thn())
			ec := rec(v.Els())
			if tc.IsEmpty() && ec.IsEmpty() {
				return rt.None[Exp]()
			}
			var thn Exp = NewTrueLit(v.Thn().Pos(), NoInfo, NoTrafos)
			if tc.IsDefined() {
				thn = tc.Get()
			}
			var els Exp = NewTrueLit(v.Els().Pos(), NoInfo, NoTrafos)
			if ec.IsDefined() {
				els = ec.Get()
			}
			return rt.Some[Exp](NewCondExp(v.Cond(), thn, els, e.Pos(), e.Info(), NoTrafos))
		case *Let:
			if rc2 := rec(v.Body()); rc2.IsDefined() {
				return rt.Some[Exp](NewLet(v.Variable(), v.Exp(), rc2.Get(), e.Pos(), e.Info(), NoTrafos))
			}
			return rt.None[Exp]()
		case *Forall:
			if rc2 := rec(v.Exp()); rc2.IsDefined() {
				q := NewForall(v.Variables(), v.Triggers(), rc2.Get(), e.Pos(), e.Info(), NoTrafos)
				if len(v.Triggers()) == 0 {
					return rt.Some[Exp](q.AutoTrigger())
				}
				return rt.Some[Exp](q)
			}
			return rt.None[Exp]()
		case *InhaleExhaleExp:
			return rec(v.Ex())
		default:
			if ap, ok := e.(AccessPredicate); ok && x.isRd(ap.Perm()) {
				loc := ap.Loc()
				perm := NewCurrentPerm(loc, loc.Pos(), NoInfo, NoTrafos)
				return rt.Some[Exp](NewImplies(NewPermLtCmp(NewNoPerm(loc.Pos(), NoInfo, NoTrafos), perm, loc.Pos(), NoInfo, NoTrafos), NewPermLtCmp(rd, perm, loc.Pos(), NoInfo, NoTrafos), e.Pos(), e.Info(), NoTrafos))
			}
			return rt.None[Exp]()
		}
	}

	// conditions, let-bound expressions and locations in the constraint may contain unfolding-expressions with rd
	if c := rec(e); c.IsDefined() {
		return rt.Some(x.replaceRd(c.Get(), rd))
	}
	return rt.None[Exp]()
}

// transformBody is private def transformBody(input: Program, body: Seqn, rd: Option[LocalVar], rdParams: Map[String, String], names: FreshNames): Seqn:
// replaces `rd` in `body` by `rd` (which is None if the enclosing method does not use rd) and encodes calls to
// methods that take an rd parameter and loops.
func (x *ARPPlugin) transformBody(input *Program, body *Seqn, rd rt.Option[*LocalVar], rdParams rt.Map[string, string], names *FreshNames) *Seqn {
	strategy := ViperStrategyObj.Context[rt.Option[*LocalVar]](func(t rt.Tuple2[Node, *ContextC[Node, rt.Option[*LocalVar]]]) (rt.Tuple2[Node, *ContextC[Node, rt.Option[*LocalVar]]], bool) {
		node, ctx := t.F1, t.F2
		switch v := node.(type) {
		case *RdPerm:
			// Cannot happen for supported programs: rd is only used in methods that get an rd parameter.
			return rt.T2[Node, *ContextC[Node, rt.Option[*LocalVar]]](NewLocalVar(ctx.C().Get().Name(), Perm, v.Pos(), v.Info(), NewNodeTrafo(v)), ctx), true
		case *MethodCall:
			if rdParams.Contains(v.MethodName()) {
				callee := input.FindMethod(v.MethodName())
				callRd := NewLocalVar(names.Fresh(fmt.Sprintf("%s_call_rd", v.MethodName())), Perm, v.Pos(), NoInfo, NoTrafos)
				scope := rt.SetOf[string]()
				for _, a := range v.Args() {
					for _, name := range Node_DeepCollect(a, func(n Node) (string, bool) {
						if lv, ok := n.(*LocalVar); ok {
							return lv.Name(), true
						}
						return "", false
					}) {
						scope = scope.Plus(name)
					}
				}
				scope = scope.Plus(callRd.Name())
				var constraints []Exp
				for _, pre := range callee.Pres() {
					instantiated := Expressions.InstantiateVariables2(pre, rt.CastSeq[*LocalVarDecl](callee.FormalArgs()), v.Args(), scope)
					if c := x.rdConstraint(instantiated, callRd); c.IsDefined() {
						constraints = append(constraints, c.Get())
					}
				}
				errT := NewErrTrafo(func(e AbstractVerificationError) (AbstractVerificationError, bool) {
					if ih, ok := e.(*InhaleFailed); ok {
						return NewPreconditionInCallFalse(v, ih.Reason(), ih.Cached()), true
					}
					return nil, false
				})
				call := NewMethodCall(v.MethodName(), rt.Append[Exp](v.Args(), callRd), v.Targets(), v.Pos(), v.Info(), v.ErrT().Plus(NewNodeTrafo(v)))
				var stmts []Stmt
				stmts = append(stmts, NewInhale(x.rdBounds(callRd), v.Pos(), Synthesized, NoTrafos))
				for _, c := range constraints {
					stmts = append(stmts, NewInhale(c, v.Pos(), Synthesized, errT))
				}
				stmts = append(stmts, call)
				encoding := NewSeqn(stmts, []Declaration{NewLocalVarDecl(callRd.Name(), Perm, v.Pos(), NoInfo, NoTrafos)}, v.Pos(), Synthesized, NoTrafos)
				return rt.T2[Node, *ContextC[Node, rt.Option[*LocalVar]]](Context_NoRec[*Seqn](ctx, encoding), ctx), true
			}
		case *While:
			if Node_ExistsDefined(v, func(n Node) (struct{}, bool) {
				_, ok := n.(*RdPerm)
				return struct{}{}, ok
			}) {
				loopRd := NewLocalVar(names.Fresh("loop_rd"), Perm, v.Pos(), NoInfo, NoTrafos)
				var constraints []Stmt
				for _, inv := range v.Invs() {
					if c := x.rdConstraint(inv, loopRd); c.IsDefined() {
						invCopy := inv
						errT := NewErrTrafo(func(e AbstractVerificationError) (AbstractVerificationError, bool) {
							if ih, ok := e.(*InhaleFailed); ok {
								return NewLoopInvariantNotEstablished(invCopy, ih.Reason(), ih.Cached()), true
							}
							return nil, false
						})
						constraints = append(constraints, NewInhale(c.Get(), v.Pos(), Synthesized, errT))
					}
				}
				loop := NewWhile(v.Cond(), rt.Map1(v.Invs(), func(inv Exp) Exp { return x.replaceRd(inv, loopRd) }), x.transformBody(input, v.Body(), rt.Some(loopRd), rdParams, names), v.Pos(), v.Info(), v.ErrT())
				stmts := append([]Stmt{NewInhale(x.rdBounds(loopRd), v.Pos(), Synthesized, NoTrafos)}, constraints...)
				stmts = append(stmts, loop)
				encoding := NewSeqn(stmts, []Declaration{NewLocalVarDecl(loopRd.Name(), Perm, v.Pos(), NoInfo, NoTrafos)}, v.Pos(), Synthesized, NoTrafos)
				return rt.T2[Node, *ContextC[Node, rt.Option[*LocalVar]]](Context_NoRec[*Seqn](ctx, encoding), ctx), true
			}
		}
		return t, false
	}, rd, Traverse.TopDown())
	return strategy.Execute(body).(*Seqn)
}

// FreshNames is the private class FreshNames(used: Set[String]): generates names that do not clash with each other or with the names in `used`.
type FreshNames struct {
	taken rt.Set[string]
}

func NewFreshNames(used rt.Set[string]) *FreshNames { return &FreshNames{taken: used} }

// Fresh is def fresh(base: String): String.
func (x *FreshNames) Fresh(base string) string {
	name := base
	if x.taken.Contains(base) {
		i := 0
		for {
			name = fmt.Sprintf("%s_%d", base, i)
			if !x.taken.Contains(name) {
				break
			}
			i++
		}
	}
	x.taken = x.taken.Plus(name)
	return name
}
