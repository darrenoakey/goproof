// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/PermissionEncoding.scala.
//
package encodings

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// PermissionEncoding is the leaf type encoding for Gobra's permission type.
type PermissionEncoding struct {
	combinators.LeafTypeEncoding
}

var _ combinators.LeafTypeEncoding = (*PermissionEncoding)(nil)

func NewPermissionEncoding() *PermissionEncoding {
	e := &PermissionEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// Typ translates an exclusive permission to Perm and a shared permission to Ref.
func (*PermissionEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := any(leafCtx).(context.Context)
	return util.NewPartialFunction(
		func(t in.Type) bool {
			t, _ = context.MatchAddressability(t)
			return context.MatchPerm(ctx, t)
		},
		func(t in.Type) vpr.Type {
			t, m := context.MatchAddressability(t)
			if !context.MatchPerm(ctx, t) {
				panic(rt.NewMatchError(t))
			}
			if m == theory.Exclusive {
				return vpr.Perm
			}
			return vpr.Ref
		},
	)
}

// Expression handles permission operations before the inherited leaf cases.
func (e *PermissionEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := any(leafCtx).(context.Context)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		// The two typed cases each attempt the outer :: extractor before
		// matching the node and the nested Perm() / Exclusive extractor.
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if context.MatchPerm(ctx, typ) && mode == theory.Exclusive {
					return permissionLiteral(n, vpr.NewNoPerm), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.PermLit); ok {
				typ, mode := context.MatchAddressability(typ)
				if context.MatchPerm(ctx, typ) && mode == theory.Exclusive {
					dividend := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.IntLit {
						return vpr.NewIntLit(n.Dividend, pos, info, errT)
					}, n)
					divisor := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.IntLit {
						return vpr.NewIntLit(n.Divisor, pos, info, errT)
					}, n)
					perm := combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FractionalPerm {
						return vpr.NewFractionalPerm(dividend, divisor, pos, info, errT)
					}, n)
					return util.UnitWriter[util.CodeKind, vpr.Exp](perm), true
				}
			}
		}
		switch n := x.(type) {
		case *in.FullPerm:
			return permissionLiteral(n, vpr.NewFullPerm), true
		case *in.NoPerm:
			return permissionLiteral(n, vpr.NewNoPerm), true
		case *in.WildcardPerm:
			return permissionLiteral(n, vpr.NewWildcardPerm), true
		case *in.CurrentPerm:
			meta := in.Meta(n)
			src := n.GetInfo()
			access := in.NewAccess(in.NewAccessiblePredicate(n.Acc.Op), in.NewFullPerm(src), src)
			return util.Map(ctx.Assertion(access), func(arg vpr.Exp) vpr.Exp {
				predicate := arg.(*vpr.PredicateAccessPredicate)
				return vpr.NewCurrentPerm(predicate.Loc(), meta.Position, meta.Info, meta.ErrorTrafo)
			}), true
		case *in.PermMinus:
			return util.Map(ctx.Expression(n.Exp), func(exp vpr.Exp) vpr.Exp {
				meta := in.Meta(n)
				return vpr.NewPermMinus(exp, meta.Position, meta.Info, meta.ErrorTrafo)
			}), true
		case *in.FractionalPerm:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewFractionalPerm), true
		case *in.PermAdd:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermAdd), true
		case *in.PermSub:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermSub), true
		case *in.PermMul:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermMul), true
		case *in.PermDiv:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermDiv), true
		case *in.PermLtCmp:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermLtCmp), true
		case *in.PermLeCmp:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermLeCmp), true
		case *in.PermGtCmp:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermGtCmp), true
		case *in.PermGeCmp:
			return permissionBinary(ctx, n, n.Left, n.Right, vpr.NewPermGeCmp), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

func permissionLiteral[T vpr.Exp](src in.Node, ctor func(vpr.Position, vpr.Info, vpr.ErrorTrafo) T) util.CodeWriter[vpr.Exp] {
	meta := in.Meta(src)
	return util.UnitWriter[util.CodeKind, vpr.Exp](ctor(meta.Position, meta.Info, meta.ErrorTrafo))
}

func permissionBinary[T vpr.Exp](ctx context.Context, src in.Node, lhs, rhs in.Expr, ctor func(vpr.Exp, vpr.Exp, vpr.Position, vpr.Info, vpr.ErrorTrafo) T) util.CodeWriter[vpr.Exp] {
	return util.FlatMap(ctx.Expression(lhs), func(left vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.Map(ctx.Expression(rhs), func(right vpr.Exp) vpr.Exp {
			meta := in.Meta(src)
			return ctor(left, right, meta.Position, meta.Info, meta.ErrorTrafo)
		})
	})
}
