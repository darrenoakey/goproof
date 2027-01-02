// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/sets/SetEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; the constructor passes this
//     encoding as Self so that they see its Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.X(t) / m` is context.MatchX(ctx, e.GetTyp()) with e.GetTyp().GetAddressability().
package sets

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	violation "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// SetEncoding is the leaf type encoding for Gobra's set and multiset types.
type SetEncoding struct {
	combinators.LeafTypeEncoding
}

// NewSetEncoding mirrors `new SetEncoding`.
func NewSetEncoding() *SetEncoding {
	e := &SetEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

var _ combinators.LeafTypeEncoding = (*SetEncoding)(nil)

// setContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func setContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		violation.Violation("set encoding applied to an incomplete translator context")
	}
	return ctx
}

// setMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func setMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// setBinary is Scala `for { l <- ctx.expression(left); r <- ctx.expression(right) } yield build(l, r)`.
func setBinary(ctx context.Context, left, right in.Expr, build func(l, r vpr.Exp) vpr.Exp) util.CodeWriter[vpr.Exp] {
	return util.FlatMap(ctx.Expression(left), func(l vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.Map(ctx.Expression(right), func(r vpr.Exp) vpr.Exp { return build(l, r) })
	})
}

// Typ translates a type into a Viper type: a Viper set or multiset when exclusive, Ref when shared.
func (e *SetEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
    return &setTypPartialFunction{ctx:setContext(leafCtx)}
}

// SetEncoding.scala26–38: the first Set case, then the distinct Multiset
// case, each uses outer / before its nested extractor. Do not merge the
// two underlying type lookups or rerun the successful case in its body.
type setTypPartialFunction struct { ctx context.Context }
func (p *setTypPartialFunction) match(x in.Type) (elem in.Type,m theory.Addressability,multi,ok bool) {
    t,m:=context.MatchAddressability(x)
    if elem,ok=context.MatchSet(p.ctx,t);ok {return elem,m,false,true}
    t,m=context.MatchAddressability(x)
    elem,ok=context.MatchMultiset(p.ctx,t)
    return elem,m,true,ok
}
func (p *setTypPartialFunction) IsDefinedAt(x in.Type) bool {
    _,_,_,ok:=p.match(x)
    return ok
}
func (p *setTypPartialFunction) ApplyOrElse(x in.Type,fallback func(in.Type)vpr.Type) vpr.Type {
    elem,m,multi,ok:=p.match(x)
    if !ok {return fallback(x)}
    if m==theory.Exclusive {
        if multi {return vpr.NewMultisetType(p.ctx.Typ(elem))}
        return vpr.NewSetType(p.ctx.Typ(elem))
    }
    return vpr.Ref
}
func (p *setTypPartialFunction) Apply(x in.Type) vpr.Type {
    return p.ApplyOrElse(x,func(y in.Type)vpr.Type{panic(rt.NewMatchError(y))})
}
func (p *setTypPartialFunction) Lift() func(in.Type)(vpr.Type,bool) {
    return func(x in.Type)(vpr.Type,bool) {
        defined:=true
        result:=p.ApplyOrElse(x,func(in.Type)vpr.Type{defined=false;return nil})
        return result,defined
    }
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
//
// Most cases are a one-to-one mapping to Viper's set operations.
//
//	R[ x in (e: mset[T]) ] -> ([x] in [e]) > 0
//	R[ x # (e: set[T]) ] -> [x] in [e] ? 1 : 0
func (e *SetEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := setContext(leafCtx)

	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.DfltVal:
			typ, mode := context.MatchAddressability(n.GetTyp())
			if t, ok := context.MatchSet(ctx, typ); ok && mode == theory.Exclusive {
				elemType := ctx.Typ(t)
				pos, info, errT := setMeta(n)
				return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewEmptySet(elemType, pos, info, errT)), true
			}
			if t, ok := context.MatchMultiset(ctx, typ); ok && mode == theory.Exclusive {
				elemType := ctx.Typ(t)
				pos, info, errT := setMeta(n)
				return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewEmptyMultiset(elemType, pos, info, errT)), true
			}

		case *in.SetLit:
			t, ok := context.MatchSet(ctx, n.GetTyp())
			if !ok {
				break
			}
			pos, info, errT := setMeta(n)
			if len(n.Exprs) == 0 {
				return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewEmptySet(ctx.Typ(t), pos, info, errT)), true
			}
			return util.Map(setExprs(ctx, n.Exprs), func(args []vpr.Exp) vpr.Exp {
				return vpr.NewExplicitSet(args, pos, info, errT)
			}), true

		case *in.MultisetLit:
			t, ok := context.MatchMultiset(ctx, n.GetTyp())
			if !ok {
				break
			}
			pos, info, errT := setMeta(n)
			if len(n.Exprs) == 0 {
				return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewEmptyMultiset(ctx.Typ(t), pos, info, errT)), true
			}
			return util.Map(setExprs(ctx, n.Exprs), func(args []vpr.Exp) vpr.Exp {
				return vpr.NewExplicitMultiset(args, pos, info, errT)
			}), true

		case *in.Length:
			if _, ok := context.MatchAnySet(ctx, n.Exp.GetTyp()); !ok {
				break
			}
			pos, info, errT := setMeta(n)
			return util.Map(ctx.Expression(n.Exp), func(v vpr.Exp) vpr.Exp {
				return vpr.NewAnySetCardinality(v, pos, info, errT)
			}), true

		case *in.Contains:
			// The Scala Set and Multiset cases have the same body, but
			// their extractors are evaluated in this order.
			contains := func() util.CodeWriter[vpr.Exp] {
				pos, info, errT := setMeta(n)
				return setBinary(ctx, n.Left, n.Right, func(vX, vE vpr.Exp) vpr.Exp {
					return vpr.NewAnySetContains(vX, vE, pos, info, errT)
				})
			}
			if _, ok := context.MatchSet(ctx, n.Right.GetTyp()); ok {
				return contains(), true
			}
			if _, ok := context.MatchMultiset(ctx, n.Right.GetTyp()); ok {
				return contains(), true
			}

		case *in.Multiplicity:
			if _, ok := context.MatchSet(ctx, n.Right.GetTyp()); ok {
				pos, info, errT := setMeta(n)
				return setBinary(ctx, n.Left, n.Right, func(vX, vE vpr.Exp) vpr.Exp {
					return vpr.NewCondExp(
						vpr.NewAnySetContains(vX, vE, pos, info, errT),
						vpr.NewIntLit(big.NewInt(1), pos, info, errT),
						vpr.NewIntLit(big.NewInt(0), pos, info, errT),
						pos, info, errT,
					)
				}), true
			}
			if _, ok := context.MatchMultiset(ctx, n.Right.GetTyp()); ok {
				pos, info, errT := setMeta(n)
				return setBinary(ctx, n.Left, n.Right, func(vX, vE vpr.Exp) vpr.Exp {
					return vpr.NewAnySetContains(vX, vE, pos, info, errT)
				}), true
			}

		case *in.Union:
			pos, info, errT := setMeta(n)
			return setBinary(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				return vpr.NewAnySetUnion(l, r, pos, info, errT)
			}), true

		case *in.Intersection:
			pos, info, errT := setMeta(n)
			return setBinary(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				return vpr.NewAnySetIntersection(l, r, pos, info, errT)
			}), true

		case *in.SetMinus:
			pos, info, errT := setMeta(n)
			return setBinary(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				return vpr.NewAnySetMinus(l, r, pos, info, errT)
			}), true

		case *in.Subset:
			pos, info, errT := setMeta(n)
			return setBinary(ctx, n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
				return vpr.NewAnySetSubset(l, r, pos, info, errT)
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// setExprs is Scala `sequence(exprs map goE)`.
func setExprs(ctx context.Context, exprs []in.Expr) util.CodeWriter[[]vpr.Exp] {
	ws := make([]util.CodeWriter[vpr.Exp], len(exprs))
	for i, x := range exprs {
		ws[i] = ctx.Expression(x)
	}
	return util.SequenceWriters(ws)
}

// IsComparable encodes whether a value is comparable or not.
//
//	isComp[ e: set[T] ] -> forall s :: { s in [e], isComp[s] } s in [e] ==> isComp[s]
//	isComp[ e: mset[T] ] -> forall s :: { s in [e], isComp[s] } (s in [e]) > 0 ==> isComp[s]
func (e *SetEncoding) IsComparable(leafCtx combinators.Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	ctx := setContext(leafCtx)
	return func(exp in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		t, ok := context.MatchAnySet(ctx, exp.GetTyp())
		if !ok {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		base := util.MustApply(e.LeafTypeEncoding.IsComparable(leafCtx), exp)
		if _, isLeft := base.Left(); isLeft {
			return base, true
		}
		pos, info, errT := setMeta(exp)
		// if this is executed, then type parameter must have dynamic comparability
		s := in.NewBoundVar("s", t, exp.GetInfo())
		vSDecl := ctx.Variable(s)
		vS := vSDecl.LocalVar()
		res := util.FlatMap(util.CodePure(ctx.Expression(exp)), func(vExp vpr.Exp) util.CodeWriter[vpr.Exp] {
			elem := ctx.IsComparable(s)
			if _, isLeft := elem.Left(); isLeft {
				violation.Violation("An incomparable set or mset entails an incomparable element type.")
			}
			return util.Map(util.CodePure(elem.Right()), func(rhs vpr.Exp) vpr.Exp {
				contains := vpr.NewAnySetContains(vS, vExp, pos, info, errT)
				// SetEncoding.scala:156-160, lhs = exp.typ match { Set; Multiset; case t => violation }.
				typ := exp.GetTyp()
				var lhs vpr.Exp
				if _, isSet := context.MatchSet(ctx, typ); isSet {
					lhs = contains
				} else if _, isMultiset := context.MatchMultiset(ctx, typ); isMultiset {
					lhs = vpr.NewGtCmp(contains, vpr.NewIntLit(big.NewInt(0), pos, info, errT), pos, info, errT)
				} else {
					violation.Violation("expected set or mset, but got " + typ.String())
				}
				return vpr.NewForall(
					[]*vpr.LocalVarDecl{vSDecl},
					[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{rhs, contains}, pos, info, errT)},
					vpr.NewImplies(lhs, rhs, pos, info, errT),
					pos, info, errT,
				)
			})
		})
		return util.Right[bool, util.CodeWriter[vpr.Exp]](res), true
	}
}
