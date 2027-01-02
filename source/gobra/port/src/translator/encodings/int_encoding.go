// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/IntEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewIntEncoding passes this
//     encoding as Self so that they see IntEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.Int` pattern and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Int() / m` is context.MatchInt(ctx, e.GetTyp()) with e.GetTyp().GetAddressability().
package encodings

import (
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// IntEncoding is the leaf type encoding for Gobra's integer type. It lazily generates the
// Viper helper functions for Go's bitwise and division/modulo semantics, and records which
// of them were used so that Finalize can add them to the program.
type IntEncoding struct {
	combinators.LeafTypeEncoding
    sourceMode bool // exact selected default IntEncoding owner

	isUsedBitAnd     bool
	isUsedBitOr      bool
	isUsedBitXor     bool
	isUsedBitClear   bool
	isUsedLeftShift  bool
	isUsedRightShift bool
	isUsedBitNeg     bool
	isUsedGoIntDiv   bool
	isUsedGoIntMod   bool

	// memoised helper functions; each is created on first use (Scala `lazy val`)
	bitwiseAndFn      *vpr.Function
	bitwiseOrFn       *vpr.Function
	bitwiseXorFn      *vpr.Function
	bitClearFn        *vpr.Function
	shiftLeftFn       *vpr.Function
	shiftRightFn      *vpr.Function
	bitwiseNegationFn *vpr.Function
	goIntDivFn        *vpr.Function
	goIntModFn        *vpr.Function
}

// NewIntEncoding mirrors `new IntEncoding`.
func NewIntEncoding() *IntEncoding {return newIntEncoding(false)}
// The original type-encoding vector's IntEncoding slot selects the
// actual source diagnostic law without changing helper construction.
func NewScopedSourceIntEncoding()*IntEncoding{return newIntEncoding(true)}
func newIntEncoding(sourceMode bool)*IntEncoding{
	e := &IntEncoding{sourceMode:sourceMode}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

var _ combinators.LeafTypeEncoding = (*IntEncoding)(nil)

// intContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func intContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("int encoding applied to an incomplete translator context")
	}
	return ctx
}

// intMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func intMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// Typ translates a type into a Viper type: Int when exclusive, Ref when shared.
func (e *IntEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := intContext(leafCtx)
	return util.NewPartialFunction(
		func(x in.Type) bool {
			x, _ = context.MatchAddressability(x)
			return context.MatchInt(ctx, x)
		},
		func(x in.Type) vpr.Type {
			x, m := context.MatchAddressability(x)
			if !context.MatchInt(ctx, x) {
				panic(rt.NewMatchError(x))
			}
			if m == theory.Exclusive {
				return vpr.Int
			}
			return vpr.Ref
		},
	)
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
func (e *IntEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := intContext(leafCtx)

	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		// The metadata of x is only read once a case matches: it is undefined for unsourced nodes.
		apply := func(fn *vpr.Function, args ...vpr.Exp) *vpr.FuncApp {
			pos, info, errT := intMeta(x)
			return vpr.FuncAppObj.Apply(fn, args, pos, info, errT)
		}
		binary := func(left, right in.Expr, build func(l, r vpr.Exp) vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(ctx.Expression(left), func(vl vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.Map(ctx.Expression(right), func(vr vpr.Exp) vpr.Exp { return build(vl, vr) })
			})
		}
		handleShift := func(shiftFunc *vpr.Function, left, right in.Expr) util.CodeWriter[vpr.Exp] {
			pos, info, errT := intMeta(x)
			return util.FlatMap(ctx.Expression(left), func(vl vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.FlatMap(ctx.Expression(right), func(vr vpr.Exp) util.CodeWriter[vpr.Exp] {
					app := vpr.FuncAppObj.Apply(shiftFunc, []vpr.Exp{vl, vr}, pos, info, errT)
					return util.Map(util.CodeErrorT(shiftError(app,e.sourceMode)), func(util.Unit) vpr.Exp { return app })
				})
			})
		}

		// Source cases are ordered: the outer :: extractor of the default case precedes
		// the literal case, and each typed operator first extracts its expression type.
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if context.MatchInt(ctx, typ) && mode == theory.Exclusive {
					pos, info, errT := intMeta(n)
					return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewIntLit(big.NewInt(0), pos, info, errT)), true
				}
			}
		}
		if lit, ok := x.(*in.IntLit); ok {
			pos, info, errT := intMeta(lit)
			return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewIntLit(lit.V, pos, info, errT)), true
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.Add); ok && context.MatchInt(ctx, typ) {
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
					pos, info, errT := intMeta(n)
					return vpr.NewAdd(l, r, pos, info, errT)
				}), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.Sub); ok && context.MatchInt(ctx, typ) {
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
					pos, info, errT := intMeta(n)
					return vpr.NewSub(l, r, pos, info, errT)
				}), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.Mul); ok && context.MatchInt(ctx, typ) {
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp {
					pos, info, errT := intMeta(n)
					return vpr.NewMul(l, r, pos, info, errT)
				}), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.Mod); ok && context.MatchInt(ctx, typ) {
				// We currently implement our own modulo algorithm to mimic what Go does. The default modulo implementation in
				// Viper does not match Go's semantics. Check https://github.com/viperproject/gobra/issues/858 and
				// https://github.com/viperproject/silver/issues/297
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp { return apply(e.goIntMod(), l, r) }), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.Div); ok && context.MatchInt(ctx, typ) {
				// We currently implement our own division algorithm to mimic what Go does. The default division implementation in
				// Viper does not match Go's semantics. Check https://github.com/viperproject/gobra/issues/858 and
				// https://github.com/viperproject/silver/issues/297
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp { return apply(e.goIntDiv(), l, r) }), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.BitAnd); ok && context.MatchInt(ctx, typ) {
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp { return apply(e.bitwiseAnd(), l, r) }), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.BitOr); ok && context.MatchInt(ctx, typ) {
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp { return apply(e.bitwiseOr(), l, r) }), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.BitXor); ok && context.MatchInt(ctx, typ) {
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp { return apply(e.bitwiseXor(), l, r) }), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.BitClear); ok && context.MatchInt(ctx, typ) {
				return binary(n.Left, n.Right, func(l, r vpr.Exp) vpr.Exp { return apply(e.bitClear(), l, r) }), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.ShiftLeft); ok && context.MatchInt(ctx, typ) {
				return handleShift(e.shiftLeft(), n.Left, n.Right), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.ShiftRight); ok && context.MatchInt(ctx, typ) {
				return handleShift(e.shiftRight(), n.Left, n.Right), true
			}
		}

		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.BitNeg); ok && context.MatchInt(ctx, typ) {
				return util.Map(ctx.Expression(n.Op), func(ve vpr.Exp) vpr.Exp { return apply(e.bitwiseNegation(), ve) }), true
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// shiftError reports a violated precondition of the shift application app as a ShiftPreconditionError.
func shiftError(app *vpr.FuncApp,sourceMode bool) util.ErrorTransformer {
	return func(x vpr.VerificationError) (reporting.VerificationError, bool) {
		pre, ok := x.(*vpr.PreconditionInAppFalse)
		if !ok {
			return nil, false
		}
		info, ok := reporting.Source(pre.OffendingNode())
		if !ok {
			return nil,false
		}
        // Source(info) is the actual pattern operand before its guard.
        // An unknown selected source equality is technical, not false.
        var caused bool
        if sourceMode{caused=reporting.ScopedSourceCausedBy(pre,app)}else{caused=reporting.CausedBy(pre,app)}
        if !caused{return nil,false}
		return reporting.NewShiftPreconditionError(info), true
	}
}

// Finalize adds every helper function that was used during encoding to the program.
func (e *IntEncoding) Finalize(addMemberFn func(vpr.Member)) {
	if e.isUsedBitAnd {
		addMemberFn(e.bitwiseAnd())
	}
	if e.isUsedBitOr {
		addMemberFn(e.bitwiseOr())
	}
	if e.isUsedBitXor {
		addMemberFn(e.bitwiseXor())
	}
	if e.isUsedBitClear {
		addMemberFn(e.bitClear())
	}
	if e.isUsedLeftShift {
		addMemberFn(e.shiftLeft())
	}
	if e.isUsedRightShift {
		addMemberFn(e.shiftRight())
	}
	if e.isUsedBitNeg {
		addMemberFn(e.bitwiseNegation())
	}
	if e.isUsedGoIntMod {
		addMemberFn(e.goIntMod())
	}
	if e.isUsedGoIntDiv {
		addMemberFn(e.goIntDiv())
	}
}

// Bitwise Operations

// bodyless builds a bodyless integer function with the given formal arguments.
func bodyless(name string, args ...*vpr.LocalVarDecl) *vpr.Function {
	return vpr.NewFunction(name, args, vpr.Int, []vpr.Exp{vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}, nil, rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

func twoIntArgs() []*vpr.LocalVarDecl {
	return []*vpr.LocalVarDecl{vpr.NewLocalVarDecl("left", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewLocalVarDecl("right", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}
}

func (e *IntEncoding) bitwiseAnd() *vpr.Function {
	if e.bitwiseAndFn == nil {
		e.isUsedBitAnd = true
		e.bitwiseAndFn = bodyless(names.BitwiseAnd, twoIntArgs()...)
	}
	return e.bitwiseAndFn
}

func (e *IntEncoding) bitwiseOr() *vpr.Function {
	if e.bitwiseOrFn == nil {
		e.isUsedBitOr = true
		e.bitwiseOrFn = bodyless(names.BitwiseOr, twoIntArgs()...)
	}
	return e.bitwiseOrFn
}

func (e *IntEncoding) bitwiseXor() *vpr.Function {
	if e.bitwiseXorFn == nil {
		e.isUsedBitXor = true
		e.bitwiseXorFn = bodyless(names.BitwiseXor, twoIntArgs()...)
	}
	return e.bitwiseXorFn
}

func (e *IntEncoding) bitClear() *vpr.Function {
	if e.bitClearFn == nil {
		e.isUsedBitClear = true
		e.bitClearFn = bodyless(names.BitClear, twoIntArgs()...)
	}
	return e.bitClearFn
}

// shiftFn builds a shift helper with the precondition that the right operand is non-negative:
// if the value at the right is < 0, it panics.
func shiftFn(name string, synthesized bool) *vpr.Function {
	var info vpr.Info = vpr.NoInfo
	if synthesized {
		info = vpr.Synthesized
	}
	left := vpr.NewLocalVarDecl("left", vpr.Int, vpr.NoPosition, info, vpr.NoTrafos)
	right := vpr.NewLocalVarDecl("right", vpr.Int, vpr.NoPosition, info, vpr.NoTrafos)
	return vpr.NewFunction(name, []*vpr.LocalVarDecl{left, right}, vpr.Int,
		[]vpr.Exp{vpr.NewGeCmp(right.LocalVar(), vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}, nil, rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

func (e *IntEncoding) shiftLeft() *vpr.Function {
	if e.shiftLeftFn == nil {
		e.isUsedLeftShift = true
		e.shiftLeftFn = shiftFn(names.ShiftLeft, true)
	}
	return e.shiftLeftFn
}

func (e *IntEncoding) shiftRight() *vpr.Function {
	if e.shiftRightFn == nil {
		e.isUsedRightShift = true
		e.shiftRightFn = shiftFn(names.ShiftRight, false)
	}
	return e.shiftRightFn
}

func (e *IntEncoding) bitwiseNegation() *vpr.Function {
	if e.bitwiseNegationFn == nil {
		e.isUsedBitNeg = true
		e.bitwiseNegationFn = bodyless(names.BitwiseNeg, vpr.NewLocalVarDecl("exp", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos))
	}
	return e.bitwiseNegationFn
}

// goIntDiv captures the semantics of the '/' operator in Go:
//
//	function goIntDiv(l: Int, r: Int): Int
//	  requires r != 0
//	  decreases _
//	{
//	  (0 <= l ? l \ r : -(-l \ r))
//	}
func (e *IntEncoding) goIntDiv() *vpr.Function {
	if e.goIntDivFn == nil {
		e.isUsedGoIntDiv = true
		lDecl := vpr.NewLocalVarDecl("l", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		rDecl := vpr.NewLocalVarDecl("r", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		l := lDecl.LocalVar()
		r := rDecl.LocalVar()
		zero := vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		rNotZero := vpr.NewNeCmp(r, zero, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		pre := []vpr.Exp{rNotZero, vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}
		// 0 <= l ? l \ r : -((-l) \ r)
		body := vpr.NewCondExp(vpr.NewLeCmp(zero, l, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewDiv(l, r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewMinus(vpr.NewDiv(vpr.NewMinus(l, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		e.goIntDivFn = vpr.NewFunction(names.IntDiv, []*vpr.LocalVarDecl{lDecl, rDecl}, vpr.Int,
			pre, nil, rt.Some[vpr.Exp](body), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}
	return e.goIntDivFn
}

// goIntMod captures the semantics of the '%' operator in Go:
//
//	function goIntMod(l: Int, r: Int): Int
//	  requires r != 0
//	  decreases _
//	{
//	  (0 <= l || l % r == 0 ? l % r : l % r - (0 <= r ? r : -r))
//	}
func (e *IntEncoding) goIntMod() *vpr.Function {
	if e.goIntModFn == nil {
		e.isUsedGoIntMod = true
		lDecl := vpr.NewLocalVarDecl("l", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		rDecl := vpr.NewLocalVarDecl("r", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		l := lDecl.LocalVar()
		r := rDecl.LocalVar()
		zero := vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		absR := vpr.NewCondExp(vpr.NewLeCmp(zero, r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), r, vpr.NewMinus(r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		rNotZero := vpr.NewNeCmp(r, zero, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		pre := []vpr.Exp{rNotZero, vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}
		// (0 <= l || l % r == 0) ? l % r : (l % r - abs(r))
		body := vpr.NewCondExp(
			vpr.NewOr(vpr.NewLeCmp(zero, l, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewEqCmp(vpr.NewMod(l, r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), zero, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NewMod(l, r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NewSub(vpr.NewMod(l, r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), absR, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
		e.goIntModFn = vpr.NewFunction(names.IntMod, []*vpr.LocalVarDecl{lDecl, rDecl}, vpr.Int,
			pre, nil, rt.Some[vpr.Exp](body), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	}
	return e.goIntModFn
}
