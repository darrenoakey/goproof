// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/PointerEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewPointerEncoding passes
//     this encoding as Self so that they see PointerEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them. Only the
//     existing ctx.* extractor needs the full translator context; subterms and
//     shared dereferences use the combinator context directly.
//
// The two super.equal branches use total partial-function application.
package encodings

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// PointerEncoding is the leaf type encoding for Gobra's pointer types.
type PointerEncoding struct {
	combinators.LeafTypeEncoding
}

// NewPointerEncoding mirrors `new PointerEncoding`.
func NewPointerEncoding() *PointerEncoding {
	e := &PointerEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

var _ combinators.LeafTypeEncoding = (*PointerEncoding)(nil)

// pointerContext recovers the complete translator context from the subset that TypeEncoding
// methods take. The translator only ever passes a context.Context; anything else is a violation.
func pointerContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("pointer encoding applied to an incomplete translator context")
	}
	return ctx
}

// Typ translates a type into a Viper type.
//
// Type[(*T)°] -> Type[T]
// Type[(*T)@] -> Ref
func (e *PointerEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := pointerContext(leafCtx)
	isDefinedAt := func(x in.Type) bool {
		x, _ = context.MatchAddressability(x)
		_, ok := context.MatchStar(ctx, x)
		return ok
	}
	apply := func(x in.Type) vpr.Type {
		x, mode := context.MatchAddressability(x)
		t, ok := context.MatchStar(ctx, x)
		if !ok {
			panic(rt.NewMatchError(x))
		}
		if mode == theory.Exclusive {
			return leafCtx.Typ(t)
		}
		return vpr.Ref
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

// Equal encodes the comparison of two expressions.
// The first and second argument is the left-hand side and right-hand side, respectively.
// An encoding for type T should be defined at left-hand sides of type T and exclusive *T.
// (Except the encoding of pointer types, which is not defined at exclusive *T to avoid a conflict).
//
// [lhs: *T@ == rhs: *T] -> [lhs] == [rhs]
// [lhs: **T° == rhs: **T] -> [lhs] == [rhs]
func (e *PointerEncoding) Equal(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	ctx := pointerContext(leafCtx)
	return func(x rt.Tuple3[in.Expr, in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		// First source case: a shared pointer on the left, then a pointer on the right.
		{
			_, lhsT := context.MatchTyped(x.F1)
			lhsT, mode := context.MatchAddressability(lhsT)
			if _, ok := context.MatchStar(ctx, lhsT); ok && mode == theory.Shared {
				_, rhsT := context.MatchTyped(x.F2)
				if _, ok := context.MatchStar(ctx, rhsT); ok {
					return util.MustApply(e.LeafTypeEncoding.Equal(leafCtx), x), true
				}
			}
		}
		// Second source case: an exclusive pointer to a pointer on the left,
		// then a pointer to a pointer on the right.
		{
			_, lhsT := context.MatchTyped(x.F1)
			lhsT, mode := context.MatchAddressability(lhsT)
			if lhsElem, ok := context.MatchStar(ctx, lhsT); ok {
				if _, ok := context.MatchStar(ctx, lhsElem); ok && mode == theory.Exclusive {
					_, rhsT := context.MatchTyped(x.F2)
					if rhsElem, ok := context.MatchStar(ctx, rhsT); ok {
						if _, ok := context.MatchStar(ctx, rhsElem); ok {
							return util.MustApply(e.LeafTypeEncoding.Equal(leafCtx), x), true
						}
					}
				}
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
//
// [dflt(*T°)] -> [dflt(T@)]
// [nil: *T°] -> [dflt(T@)]
func (e *PointerEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := pointerContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if t, ok := context.MatchStar(ctx, typ); ok && mode == theory.Exclusive {
					return leafCtx.Expression(in.NewDfltVal(t, n.GetInfo())), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.NilLit); ok {
				if t, ok := context.MatchStar(ctx, typ); ok {
					return leafCtx.Expression(in.NewDfltVal(t, n.GetInfo())), true
				}
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// Reference encodes the reference of an expression.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at shared operations on type T.
// Super implements shared variables with Variable.
//
// Ref[*e] -> [e]
func (e *PointerEncoding) Reference(leafCtx combinators.Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] {
	return rt.OrElse(func(x in.Location) (util.CodeWriter[vpr.Exp], bool) {
		_, typ := context.MatchTyped(x)
		if loc, ok := x.(*in.Deref); ok {
			_, mode := context.MatchAddressability(typ)
			if mode == theory.Shared {
				return leafCtx.Expression(loc.Exp), true
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Reference(leafCtx))
}
