// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/FloatEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewFloatEncoding passes this
//     encoding as Self so that they see FloatEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Float32() / m` is context.MatchFloat32(ctx, e.GetTyp()) together with
//     e.GetTyp().GetAddressability(); in.Float32T(_) and in.IntT(_, _) match the type itself.
//   - As in Scala, isDefinedAt of Typ only tests the patterns. The width of an exclusive float is
//     marked as used when Typ is applied, not when it guards another case.
package encodings

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// FloatEncoding is the leaf type encoding for Gobra's float32 and float64 types. Floats are
// encoded as Viper Ints; the arithmetic is modelled by uninterpreted Viper functions that are
// added to the program by Finalize only when the corresponding width was used.
type FloatEncoding struct {
	combinators.LeafTypeEncoding

	isUsed32 bool
	isUsed64 bool

	floatType32Val rt.Lazy[vpr.Type]
	floatType64Val rt.Lazy[vpr.Type]

	addFloat32Fn  rt.Lazy[*vpr.Function]
	addFloat64Fn  rt.Lazy[*vpr.Function]
	subFloat32Fn  rt.Lazy[*vpr.Function]
	subFloat64Fn  rt.Lazy[*vpr.Function]
	divFloat32Fn  rt.Lazy[*vpr.Function]
	divFloat64Fn  rt.Lazy[*vpr.Function]
	mulFloat32Fn  rt.Lazy[*vpr.Function]
	mulFloat64Fn  rt.Lazy[*vpr.Function]
	fromIntTo32Fn rt.Lazy[*vpr.Function]
	fromIntTo64Fn rt.Lazy[*vpr.Function]
	from32ToIntFn rt.Lazy[*vpr.Function]
	from64ToIntFn rt.Lazy[*vpr.Function]
}

var _ combinators.LeafTypeEncoding = (*FloatEncoding)(nil)

// NewFloatEncoding mirrors `new FloatEncoding`.
func NewFloatEncoding() *FloatEncoding {
	e := &FloatEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// floatContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func floatContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("float encoding applied to an incomplete translator context")
	}
	return ctx
}

// Typ translates a type into a Viper type: Int for exclusive floats, Ref for shared ones.
func (e *FloatEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := floatContext(leafCtx)
	matches := func(x in.Type, match func(context.Context, in.Type) bool, mode theory.Addressability) bool {
		typ, m := context.MatchAddressability(x)
		return match(ctx, typ) && m == mode
	}
	isDefinedAt := func(x in.Type) bool {
		switch {
		case matches(x, context.MatchFloat32, theory.Exclusive):
			return true
		case matches(x, context.MatchFloat64, theory.Exclusive):
			return true
		case matches(x, context.MatchFloat32, theory.Shared):
			return true
		case matches(x, context.MatchFloat64, theory.Shared):
			return true
		}
		return false
	}
	apply := func(x in.Type) vpr.Type {
		switch {
		case matches(x, context.MatchFloat32, theory.Exclusive):
			return e.floatType32()
		case matches(x, context.MatchFloat64, theory.Exclusive):
			return e.floatType64()
		case matches(x, context.MatchFloat32, theory.Shared):
			return vpr.Ref
		case matches(x, context.MatchFloat64, theory.Shared):
			return vpr.Ref
		}
		panic(rt.NewMatchError(x))
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

// floatType32 is the Viper type of float32 values. Evaluating it records that float32 is used.
func (e *FloatEncoding) floatType32() vpr.Type {
	return e.floatType32Val.Get(func() vpr.Type {
		e.isUsed32 = true
		return vpr.Int
	})
}

// floatType64 is the Viper type of float64 values. Evaluating it records that float64 is used.
func (e *FloatEncoding) floatType64() vpr.Type {
	return e.floatType64Val.Get(func() vpr.Type {
		e.isUsed64 = true
		return vpr.Int
	})
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
// X stands for either 32 or 64 below:
//
//	[ dflt(x: floatX) ] -> [ floatX(0) ]
//	[ (x: floatX) + (y: floatX) ] -> addFloatX([ x ], [ y ])
//	[ (x: floatX) - (y: floatX) ] -> subFloatX([ x ], [ y ])
//	[ (x: floatX) * (y: floatX) ] -> mulFloatX([ x ], [ y ])
//	[ (x: floatX) / (y: floatX) ] -> divFloatX([ x ], [ y ])
//	[ floatX(x: int) ] -> fromIntToX([ x ])
func (e *FloatEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	type expWriter = util.CodeWriter[vpr.Exp]

	ctx := floatContext(leafCtx)
	is32 := func(x in.Expr) bool {
		_, typ := context.MatchTyped(x)
		return context.MatchFloat32(ctx, typ)
	}
	is64 := func(x in.Expr) bool {
		_, typ := context.MatchTyped(x)
		return context.MatchFloat64(ctx, typ)
	}

	// call is Scala `withSrc(vpr.FuncApp(fn, args), src)`.
	call := func(fn *vpr.Function, src in.Expr, args ...vpr.Exp) vpr.Exp {
		return combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
			return vpr.FuncAppObj.Apply(fn, args, pos, info, errT)
		}, src)
	}
	zero := func() vpr.Exp { return vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) }
	unary := func(src, arg in.Expr, fn func() *vpr.Function) (expWriter, bool) {
		return util.Map(ctx.Expression(arg), func(vArg vpr.Exp) vpr.Exp { return call(fn(), src, vArg) }), true
	}
	binary := func(src, l, r in.Expr, fn func() *vpr.Function) (expWriter, bool) {
		return util.FlatMap(ctx.Expression(l), func(lE vpr.Exp) expWriter {
			return util.Map(ctx.Expression(r), func(rE vpr.Exp) vpr.Exp { return call(fn(), src, lE, rE) })
		}), true
	}

	return rt.OrElse(func(x in.Expr) (expWriter, bool) {
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if context.MatchFloat32(ctx, typ) && mode == theory.Exclusive {
					return util.UnitWriter[util.CodeKind](call(e.fromIntTo32(), n, zero())), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if context.MatchFloat64(ctx, typ) && mode == theory.Exclusive {
					return util.UnitWriter[util.CodeKind](call(e.fromIntTo64(), n, zero())), true
				}
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.Add); ok && context.MatchFloat32(ctx, typ) {
				return binary(n, n.Left, n.Right, e.addFloat32)
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.Add); ok && context.MatchFloat64(ctx, typ) {
				return binary(n, n.Left, n.Right, e.addFloat64)
			}
		}

		switch n := x.(type) {
		case *in.Sub:
			switch {
			case is32(n.Left) && is32(n.Right):
				return binary(n, n.Left, n.Right, e.subFloat32)
			case is64(n.Left) && is64(n.Right):
				return binary(n, n.Left, n.Right, e.subFloat64)
			}

		case *in.Mul:
			switch {
			case is32(n.Left) && is32(n.Right):
				return binary(n, n.Left, n.Right, e.mulFloat32)
			case is64(n.Left) && is64(n.Right):
				return binary(n, n.Left, n.Right, e.mulFloat64)
			}

		case *in.Div:
			switch {
			case is32(n.Left) && is32(n.Right):
				return binary(n, n.Left, n.Right, e.divFloat32)
			case is64(n.Left) && is64(n.Right):
				return binary(n, n.Left, n.Right, e.divFloat64)
			}

		case *in.Conversion:
			switch n.NewType.(type) {
			case *in.Float32T:
				_, typ := context.MatchTyped(n.Expr)
				if context.MatchInt(ctx, typ) {
					return unary(n, n.Expr, e.fromIntTo32)
				}
			case *in.Float64T:
				_, typ := context.MatchTyped(n.Expr)
				if context.MatchInt(ctx, typ) {
					return unary(n, n.Expr, e.fromIntTo64)
				}
			case *in.IntT:
				switch {
				case is32(n.Expr):
					return unary(n, n.Expr, e.from32ToInt)
				case is64(n.Expr):
					return unary(n, n.Expr, e.from64ToInt)
				}
			}
		}
		return expWriter{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// Finalize adds the helper functions of the used widths. As upstream, from32ToInt is only added
// when float64 is used.
func (e *FloatEncoding) Finalize(addMemberFn func(vpr.Member)) {
	if e.isUsed32 {
		addMemberFn(e.addFloat32())
		addMemberFn(e.subFloat32())
		addMemberFn(e.mulFloat32())
		addMemberFn(e.divFloat32())
		addMemberFn(e.fromIntTo32())
	}
	if e.isUsed64 {
		addMemberFn(e.addFloat64())
		addMemberFn(e.subFloat64())
		addMemberFn(e.mulFloat64())
		addMemberFn(e.divFloat64())
		addMemberFn(e.fromIntTo64())
		addMemberFn(e.from32ToInt())
		addMemberFn(e.from64ToInt())
	}
}

// binaryFloatFn generates
//
//	function name(l: typ, r: typ): typ
func binaryFloatFn(name string, typ func() vpr.Type) *vpr.Function {
	argL := vpr.NewLocalVarDecl("l", typ(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	argR := vpr.NewLocalVarDecl("r", typ(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	return vpr.NewFunction(name, []*vpr.LocalVarDecl{argL, argR}, typ(), nil, nil, rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// unaryFloatFn generates
//
//	function name(n: argTyp): typ
func unaryFloatFn(name string, argTyp, typ func() vpr.Type) *vpr.Function {
	arg := vpr.NewLocalVarDecl("n", argTyp(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	return vpr.NewFunction(name, []*vpr.LocalVarDecl{arg}, typ(), nil, nil, rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

func (e *FloatEncoding) addFloat32() *vpr.Function {
	return e.addFloat32Fn.Get(func() *vpr.Function { return binaryFloatFn("addFloat32", e.floatType32) })
}

func (e *FloatEncoding) addFloat64() *vpr.Function {
	return e.addFloat64Fn.Get(func() *vpr.Function { return binaryFloatFn("addFloat64", e.floatType64) })
}

func (e *FloatEncoding) subFloat32() *vpr.Function {
	return e.subFloat32Fn.Get(func() *vpr.Function { return binaryFloatFn("subFloat32", e.floatType32) })
}

func (e *FloatEncoding) subFloat64() *vpr.Function {
	return e.subFloat64Fn.Get(func() *vpr.Function { return binaryFloatFn("subFloat64", e.floatType64) })
}

func (e *FloatEncoding) divFloat32() *vpr.Function {
	return e.divFloat32Fn.Get(func() *vpr.Function { return binaryFloatFn("divFloat32", e.floatType32) })
}

func (e *FloatEncoding) divFloat64() *vpr.Function {
	return e.divFloat64Fn.Get(func() *vpr.Function { return binaryFloatFn("divFloat64", e.floatType64) })
}

func (e *FloatEncoding) mulFloat32() *vpr.Function {
	return e.mulFloat32Fn.Get(func() *vpr.Function { return binaryFloatFn("mulFloat32", e.floatType32) })
}

func (e *FloatEncoding) mulFloat64() *vpr.Function {
	return e.mulFloat64Fn.Get(func() *vpr.Function { return binaryFloatFn("mulFloat64", e.floatType64) })
}

func (e *FloatEncoding) fromIntTo32() *vpr.Function {
	return e.fromIntTo32Fn.Get(func() *vpr.Function { return unaryFloatFn("fromIntTo32", e.floatType32, e.floatType32) })
}

func (e *FloatEncoding) fromIntTo64() *vpr.Function {
	return e.fromIntTo64Fn.Get(func() *vpr.Function { return unaryFloatFn("fromIntTo64", e.floatType64, e.floatType64) })
}

func (e *FloatEncoding) from32ToInt() *vpr.Function {
	return e.from32ToIntFn.Get(func() *vpr.Function { return unaryFloatFn("from32ToInt", e.floatType32, func() vpr.Type { return vpr.Int }) })
}

func (e *FloatEncoding) from64ToInt() *vpr.Function {
	return e.from64ToIntFn.Get(func() *vpr.Function { return unaryFloatFn("from64ToInt", e.floatType64, func() vpr.Type { return vpr.Int }) })
}
