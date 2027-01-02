// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/preds/PredEncoding.scala.

package preds

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// PredEncoding lowers first-class predicate expression types, values and permissions.
type PredEncoding struct {
	combinators.LeafTypeEncoding
	defunc DefuncComponent
    sourceMode bool // exact selected default PredEncoding diagnostic owner
}

var _ combinators.LeafTypeEncoding = (*PredEncoding)(nil)

func NewPredEncoding() *PredEncoding {return newPredEncoding(false)}
// Select only the actual predicate fold/unfold source diagnostic guard;
// the original defunc component construction remains at this slot.
func NewScopedSourcePredEncoding()*PredEncoding{return newPredEncoding(true)}
func newPredEncoding(sourceMode bool)*PredEncoding{
	e := &PredEncoding{defunc: NewDefuncComponentImpl(),sourceMode:sourceMode}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

func (e *PredEncoding) Finalize(addMemberFn func(vpr.Member)) { e.defunc.Finalize(addMemberFn) }

func (e *PredEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := predicateContext(leafCtx)
	isDefinedAt := func(t in.Type) bool {
		t, _ = context.MatchAddressability(t)
		_, ok := context.MatchPred(ctx, t)
		return ok
	}
	apply := func(t in.Type) vpr.Type {
		t, m := context.MatchAddressability(t)
		ts, ok := context.MatchPred(ctx, t)
		if !ok {
			panic(rt.NewMatchError(t))
		}
		if m == theory.Exclusive {
			return e.defunc.Typ(ts, ctx)
		}
		return vpr.Ref
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

// Component operations use the full translator context behind a leaf hook.
func predicateContext(ctx combinators.Context) context.Context {
	return any(ctx).(context.Context)
}

func predicateMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

func encodeConstructorArgs(args []in.ExprOpt, ctx context.Context) util.CodeWriter[[]vpr.Exp] {
	ws := make([]util.CodeWriter[vpr.Exp], len(args))
	for i, arg := range args {
		if arg.Defined {
			ws[i] = ctx.Expression(arg.Value)
		} else {
			ws[i] = util.UnitWriter[util.CodeKind, vpr.Exp](nil)
		}
	}
	return util.SequenceWriters(ws)
}

func encodePredicateArgs(args []in.Expr, ctx context.Context) util.CodeWriter[[]vpr.Exp] {
	ws := make([]util.CodeWriter[vpr.Exp], len(args))
	for i, arg := range args {
		ws[i] = ctx.Expression(arg)
	}
	return util.SequenceWriters(ws)
}

func (e *PredEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := predicateContext(leafCtx)
	return rt.OrElse(func(expr in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		{
			node, typ := context.MatchTyped(expr)
			if n, ok := node.(*in.PredicateConstructor); ok {
				t, mode := context.MatchAddressability(typ)
				if _, ok := context.MatchPred(ctx, t); ok && mode == theory.Exclusive {
					pos, info, errT := predicateMeta(n)
					return util.Map(encodeConstructorArgs(n.Args, ctx), func(args []vpr.Exp) vpr.Exp {
						return e.defunc.Construct(n.Proxy, n.ProxyT.Args, args, pos, info, errT, ctx)
					}), true
				}
			}
		}
		{
			node, typ := context.MatchTyped(expr)
			if n, ok := node.(*in.DfltVal); ok {
				t, mode := context.MatchAddressability(typ)
				if ts, ok := context.MatchPred(ctx, t); ok && mode == theory.Exclusive {
					pos, info, errT := predicateMeta(n)
					return util.UnitWriter[util.CodeKind](e.defunc.Default(ts, pos, info, errT, ctx)), true
				}
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

func (e *PredEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	ctx := predicateContext(leafCtx)
	return rt.OrElse(func(assertion in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		n, ok := assertion.(*in.Access)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		access, ok := n.E.(*in.AccessiblePredExpr)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		instance := access.Op
		baseExpr, baseType := context.MatchTyped(instance.Base)
		ts, ok := context.MatchPred(ctx, baseType)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := predicateMeta(n)
		return util.FlatMap(encodePredicateArgs(instance.Args, ctx), func(args []vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(ctx.Expression(baseExpr), func(base vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.Map(ctx.Expression(n.P), func(perm vpr.Exp) vpr.Exp {
					return vpr.NewPredicateAccessPredicate(e.defunc.Instance(base, ts, args, pos, info, errT, ctx), rt.Some(perm), pos, info, errT)
				})
			})
		}), true
	}, e.LeafTypeEncoding.Assertion(leafCtx))
}

func mergePredicateArgs(ctorArgs []in.ExprOpt, instanceArgs []in.Expr) []in.Expr {
	args := make([]in.Expr, len(ctorArgs))
	for i, arg := range ctorArgs {
		if arg.Defined {
			args[i] = arg.Value
		} else {
			// Scala tuple RHS `(ys.tail, res :+ ys.head)` takes tail first.
			if len(instanceArgs) == 0 {
				panic(rt.NewThrowableOf("java.lang.UnsupportedOperationException", "empty.tail"))
			}
			ys := instanceArgs
			instanceArgs = ys[1:]
			args[i] = ys[0]
		}
	}
	return args
}

func (e *PredEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := predicateContext(leafCtx)
	return rt.OrElse(func(stmt in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		var base *in.PredicateConstructor
		var args []in.Expr
		var perm in.Expr
		var folding bool
		switch n := stmt.(type) {
		case *in.PredExprFold:
			base, args, perm, folding = n.Base, n.Args, n.P, true
		case *in.PredExprUnfold:
			base, args, perm = n.Base, n.Args, n.P
		default:
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		_, baseType := context.MatchTyped(base)
		ctorTypes, ok := context.MatchPred(ctx, baseType)
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		pos, info, errT := predicateMeta(stmt)
		w := util.FlatMap(encodeConstructorArgs(base.Args, ctx), func(ctorArgs []vpr.Exp) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(encodePredicateArgs(args, ctx), func(instanceArgs []vpr.Exp) util.CodeWriter[vpr.Stmt] {
				proxy, qArgs := base.Proxy, mergePredicateArgs(base.Args, args)
				eval := func() *vpr.PredicateAccess {
					ctor := e.defunc.Construct(proxy, base.ProxyT.Args, ctorArgs, pos, info, errT, ctx)
					return e.defunc.Instance(ctor, ctorTypes, instanceArgs, pos, info, errT, ctx)
				}
				if folding {
					return util.FlatMap(e.ProxyAccess(proxy, qArgs, perm, stmt.GetInfo(), ctx), func(acc *vpr.PredicateAccessPredicate) util.CodeWriter[vpr.Stmt] {
						fold := vpr.NewFold(acc, pos, info, errT)
						return util.FlatMap(util.CodeWrite(fold), func(util.Unit) util.CodeWriter[vpr.Stmt] {
							return util.FlatMap(util.CodeErrorT(foldError(fold,e.sourceMode)), func(util.Unit) util.CodeWriter[vpr.Stmt] {
								return util.FlatMap(util.CodeWrite(vpr.NewExhale(acc, pos, info, errT)), func(util.Unit) util.CodeWriter[vpr.Stmt] {
									instance := eval()
									return util.Map(ctx.Expression(perm), func(p vpr.Exp) vpr.Stmt {
										return vpr.NewInhale(vpr.NewPredicateAccessPredicate(instance, rt.Some(p), pos, info, errT), pos, info, errT)
									})
								})
							})
						})
					})
				}
				return util.FlatMap(ctx.Expression(perm), func(p vpr.Exp) util.CodeWriter[vpr.Stmt] {
					exhale := vpr.NewExhale(vpr.NewPredicateAccessPredicate(eval(), rt.Some(p), pos, info, errT), pos, info, errT)
					return util.FlatMap(util.CodeWrite(exhale), func(util.Unit) util.CodeWriter[vpr.Stmt] {
						return util.FlatMap(util.CodeErrorT(unfoldError(exhale,e.sourceMode)), func(util.Unit) util.CodeWriter[vpr.Stmt] {
							return util.FlatMap(e.ProxyAccess(proxy, qArgs, perm, stmt.GetInfo(), ctx), func(acc *vpr.PredicateAccessPredicate) util.CodeWriter[vpr.Stmt] {
								return util.Map(util.CodeWrite(vpr.NewInhale(acc, pos, info, errT)), func(util.Unit) vpr.Stmt {
									return vpr.NewUnfold(acc, pos, info, errT)
								})
							})
						})
					})
				})
			})
		})
		return util.CodeSeqn(w), true
	}, e.LeafTypeEncoding.Statement(leafCtx))
}

func foldError(fold *vpr.Fold,sourceMode bool) reporting.ErrorTransformer {
	return func(err vpr.VerificationError) (reporting.VerificationError, bool) {
		e, ok := err.(*vpr.FoldFailed)
		if !ok {
			return nil, false
		}
		info, ok := reporting.Source(e.OffendingNode())
		if !ok {
			return nil, false
		}
		reason := e.Reason()
        var caused bool
        if sourceMode{caused=reporting.ScopedSourceCausedBy(e,fold)}else{caused=reporting.CausedBy(e,fold)}
		if !caused {
			return nil, false
		}
		return reporting.NewFoldError(info).DueTo(reporting.DefaultTranslate(reason)), true
	}
}

func unfoldError(exhale *vpr.Exhale,sourceMode bool) reporting.ErrorTransformer {
	return func(err vpr.VerificationError) (reporting.VerificationError, bool) {
		e, ok := err.(*vpr.ExhaleFailed)
		if !ok {
			return nil, false
		}
		info, ok := reporting.Source(e.OffendingNode())
		if !ok {
			return nil, false
		}
		reason := e.Reason()
        var caused bool
        if sourceMode{caused=reporting.ScopedSourceCausedBy(e,exhale)}else{caused=reporting.CausedBy(e,exhale)}
		if !caused {
			return nil, false
		}
		return reporting.NewUnfoldError(info).DueTo(reporting.DefaultTranslate(reason)), true
	}
}

// ProxyAccess translates acc(proxy(args), perm) through the context so that
// dispatching interface predicates and ordinary predicates follow the same path.
func (e *PredEncoding) ProxyAccess(proxy in.PredicateProxy, args []in.Expr, perm in.Expr, src reporting.ParserInfo, ctx context.Context) util.CodeWriter[*vpr.PredicateAccessPredicate] {
	var access in.PredicateAccess
	switch p := proxy.(type) {
	case *in.FPredicateProxy:
		access = in.NewFPredicateAccess(p, args, src)
	case *in.MPredicateProxy:
		// Scala Vector.head is evaluated before Vector.tail.
		if len(args) == 0 {
			panic(rt.NewNoSuchElementException("empty.head"))
		}
		access = in.NewMPredicateAccess(args[0], p, args[1:], src)
	default:
		panic(rt.NewMatchError(proxy))
	}
	return util.Map(ctx.Assertion(in.NewAccess(in.NewAccessiblePredicate(access), perm, src)), func(x vpr.Exp) *vpr.PredicateAccessPredicate {
		return rt.As[*vpr.PredicateAccessPredicate](x)
	})
}
