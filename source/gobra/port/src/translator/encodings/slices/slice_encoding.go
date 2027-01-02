// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/slices/SliceEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewSliceEncoding passes this
//     encoding as Self so that they see SliceEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns, the
//     generators and the translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Slice(t) / m` is context.MatchSlice(ctx, e.GetTyp()) together with
//     e.GetTyp().GetAddressability().
package slices

import (
	"fmt"
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/viper/deps/scalachamp"
	"gobra-direct/util/scalasilver"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/arrays"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// sliceBound selects whether a slice cell-permission quantifier ranges up to len or cap.
type sliceBound int

const (
	sliceBoundLen sliceBound = iota
	sliceBoundCap
)

// typeKey is an internal type as the argument of a function generator. The generators compare their
// arguments with rt.Equal; Equals and HashCode provide Scala's case-class equality on types.
type typeKey[T in.Type] struct{ typ T }

func (k typeKey[T]) Equals(other any) bool {
	o, ok := other.(typeKey[T])
	return ok && in.EqualTypes(k.typ, o.typ)
}

// HashCode is consistent with Equals: equal types have equal serializations.
func (k typeKey[T]) HashCode() int32 { return rt.Hash(names.SerializeType(k.typ)) }

// SliceEncoding is the leaf type encoding for Gobra's slice type.
type SliceEncoding struct {
	combinators.LeafTypeEncoding

	arrayEmb arrays.SharedArrayEmbedding
    sourceMode bool // exact selected SliceEncoding owner

	constructGenerator    context.FunctionGenerator[vpr.Type]
	fullSliceFromArrayGen context.FunctionGenerator[vpr.Type]
	fullSliceFromSliceGen context.FunctionGenerator[vpr.Type]
	sliceFromArrayGen     context.FunctionGenerator[vpr.Type]
	sliceFromSliceGen     context.FunctionGenerator[vpr.Type]
	sliceToSeqGen         context.FunctionGenerator[typeKey[*in.SliceT]]
	nilSliceGen           context.FunctionGenerator[typeKey[in.Type]]
}

var _ combinators.LeafTypeEncoding = (*SliceEncoding)(nil)

// generateFunctionBodies is false: the slice helper functions are emitted without bodies.
const generateFunctionBodies = false

// NewSliceEncoding constructs a SliceEncoding over the given shared array embedding.
func NewSliceEncoding(arrayEmb arrays.SharedArrayEmbedding) *SliceEncoding{return newSliceEncoding(arrayEmb,false)}

// Dormant actual source constructor over the selected retained array owner.
func NewScopedSourceSliceEncoding(arrayEmb arrays.SharedArrayEmbedding)*SliceEncoding{return newSliceEncoding(arrayEmb,true)}

func newSliceEncoding(arrayEmb arrays.SharedArrayEmbedding,sourceMode bool)*SliceEncoding{
	e := &SliceEncoding{arrayEmb: arrayEmb,sourceMode:sourceMode}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	e.constructGenerator = newSliceSilverGenerator(sourceMode,e.genConstruct)
	e.fullSliceFromArrayGen = newSliceSilverGenerator(sourceMode,e.genFullSliceFromArray)
	e.fullSliceFromSliceGen = newSliceSilverGenerator(sourceMode,e.genFullSliceFromSlice)
	e.sliceFromArrayGen = newSliceSilverGenerator(sourceMode,e.genSliceFromArray)
	e.sliceFromSliceGen = newSliceSilverGenerator(sourceMode,e.genSliceFromSlice)
	e.sliceToSeqGen = newSliceInternalGenerator[*in.SliceT](sourceMode,e.genSliceToSeq)
	e.nilSliceGen = newSliceInternalGenerator[in.Type](sourceMode,e.genNilSlice)
	return e
}

// Five actual source FunctionGenerator[vpr.Type] owners of SliceEncoding
// use the already reviewed closed Silver Type key law, not serialization.
func newSliceSilverGenerator(sourceMode bool,gen func(vpr.Type,context.Context)*vpr.Function)context.FunctionGenerator[vpr.Type]{
    if !sourceMode{return context.NewFunctionGenerator(gen)}
    keys,known:=scalachamp.NewOps(scalasilver.SourceTypeHash,scalasilver.SourceTypeEqual,scalasilver.SourceTypeSame)
    if !known{panic("source slice Silver Type key operations unavailable")}
    return context.NewScopedSourceFunctionGenerator(keys,gen)
}

// The original two remaining generator keys are bare in.SliceT and
// in.Type objects. Native typeKey has exactly one retained type reference,
// not a fresh source Tuple or case class. Source identity is the underlying
// actual type pointer; the native wrapper is only a lossless projection.
func newSliceInternalGenerator[T in.Type](sourceMode bool,gen func(typeKey[T],context.Context)*vpr.Function)context.FunctionGenerator[typeKey[T]]{
    if !sourceMode{return context.NewFunctionGenerator(gen)}
    keys,known:=scalachamp.NewOps(
        func(k typeKey[T])(uint32,bool){return in.ScopedSourceInternalTypeHash(k.typ)},
        func(a,b typeKey[T])(bool,bool){return in.ScopedSourceInternalTypeEqual(a.typ,b.typ)},
        func(a,b typeKey[T])(bool,bool){return in.ScopedSourceInternalTypeSame(a.typ,b.typ)},
    )
    if !known{panic("source slice internal Type key operations unavailable")}
    return context.NewScopedSourceFunctionGenerator(keys,gen)
}

// sliceContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func sliceContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("slice encoding applied to an incomplete translator context")
	}
	return ctx
}

// sliceMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func sliceMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// freshName is Scala ctx.freshNames.next() on the (infinite) fresh-name iterator.
func freshName(ctx context.Context) string {
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	return name
}

// intLit is Scala in.IntLit(v)(info) with its default kind and base.
func intLit(v *big.Int, info reporting.ParserInfo) *in.IntLit {
	return in.NewIntLit(v, gobrautil.UnboundedInteger, gobrautil.Decimal, info)
}

// Finalize registers all generated slice helper members.
func (e *SliceEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.constructGenerator.Finalize(addMemberFn)
	e.fullSliceFromArrayGen.Finalize(addMemberFn)
	e.fullSliceFromSliceGen.Finalize(addMemberFn)
	e.sliceFromArrayGen.Finalize(addMemberFn)
	e.sliceFromSliceGen.Finalize(addMemberFn)
	e.sliceToSeqGen.Finalize(addMemberFn)
	e.nilSliceGen.Finalize(addMemberFn)
}

// Typ translates a slice type into a Viper type: the slice domain type when exclusive, Ref when shared.
func (e *SliceEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
    return &sliceTypPartialFunction{ctx:sliceContext(leafCtx)}
}

// SliceEncoding.scala46–51: match the outer / before the nested extractor.
// Guard-only lookup and the case-literal body retain the same successful
// element and addressability from their one match; shared has no Typ effect.
type sliceTypPartialFunction struct { ctx context.Context }
func (p *sliceTypPartialFunction) match(x in.Type) (in.Type,theory.Addressability,bool) {
    t,m:=context.MatchAddressability(x)
    elem,ok:=context.MatchSlice(p.ctx,t)
    return elem,m,ok
}
func (p *sliceTypPartialFunction) IsDefinedAt(x in.Type) bool {
    _,_,ok:=p.match(x)
    return ok
}
func (p *sliceTypPartialFunction) ApplyOrElse(x in.Type,fallback func(in.Type)vpr.Type) vpr.Type {
    elem,m,ok:=p.match(x)
    if !ok {return fallback(x)}
    if m==theory.Exclusive {return p.ctx.Slice().Typ(p.ctx.Typ(elem))}
    return vpr.Ref
}
func (p *sliceTypPartialFunction) Apply(x in.Type) vpr.Type {
    return p.ApplyOrElse(x,func(y in.Type)vpr.Type{panic(rt.NewMatchError(y))})
}
func (p *sliceTypPartialFunction) Lift() func(in.Type)(vpr.Type,bool) {
    return func(x in.Type)(vpr.Type,bool) {
        defined:=true
        result:=p.ApplyOrElse(x,func(in.Type)vpr.Type{defined=false;return nil})
        return result,defined
    }
}

// Assertion encodes assertions.
//
//	[acc(m: []T, perm)] -> getCellPerms(m, perm, SliceBound.Len)
func (e *SliceEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	ctx := sliceContext(leafCtx)
	return rt.OrElse(func(x in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		n, ok := x.(*in.Access)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		acc, ok := n.E.(*in.AccessibleExprAccess)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		if _, ok := context.MatchSlice(ctx, acc.Op.GetTyp()); !ok || !context.MatchPerm(ctx, n.P.GetTyp()) {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		// in practice, requiring permissions to all elements within the length of the slice
		// seems to be more common than requiring permissions to all elements within the capacity
		return e.getCellPerms(ctx, acc.Op, n.P, sliceBoundLen), true
	}, e.LeafTypeEncoding.Assertion(leafCtx))
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
//	R[ dflt([]T°) ] -> nilSlice()
//	R[ dflt([]T@) ] -> null
//	R[ nil: []T° ] -> nilSlice()
//	R[ len(e: []T) ] -> slen([e])
//	R[ cap(e: []T) ] -> scap([e])
//	R[ (e: [n]T@)[e1:e2] ] -> sliceFromArray([e], [e1], [e2])
//	R[ (e: *[n]T)[e1:e2] ] -> sliceFromArray([*e], [e1], [e2])
//	R[ (e: [n]T@)[e1:e2:e3] ] -> fullSliceFromArray([e], [e1], [e2], [e3])
//	R[ (e: *[n]T)[e1:e2:e3] ] -> fullSliceFromArray([*e], [e1], [e2], [e3])
//	R[ (e: []T)[e1:e2] ] -> sliceFromSlice([e], [e1], [e2])
//	R[ (e: []T)[e1:e2:e3] ] -> fullSliceFromSlice([e], [e1], [e2], [e3])
//	R[ seq(e: []T) ] -> sliceToSeq([e])
func (e *SliceEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := sliceContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.DfltVal:
			typ, mode := context.MatchAddressability(n.GetTyp())
			if t, ok := context.MatchSlice(ctx, typ); ok {
				if mode == theory.Exclusive {
					return e.nilSliceWriter(t, n, ctx), true
				}
				return util.UnitWriter[util.CodeKind](vpr.Exp(combinators.WithSrc(vpr.NewNullLit, n))), true
			}

		case *in.NilLit:
			typ, mode := context.MatchAddressability(n.GetTyp())
			if t, ok := context.MatchSlice(ctx, typ); ok && mode == theory.Exclusive {
				return e.nilSliceWriter(t, n, ctx), true
			}

		case *in.Length:
			if _, ok := context.MatchSlice(ctx, n.Exp.GetTyp()); ok {
				return util.Map(ctx.Expression(n.Exp), func(expT vpr.Exp) vpr.Exp {
					slice := ctx.Slice()
					pos, info, errT := sliceMeta(n.Exp)
					return slice.Len(expT, pos, info, errT)
				}), true
			}

		case *in.Capacity:
			if _, ok := context.MatchSlice(ctx, n.Exp.GetTyp()); ok {
				return util.Map(ctx.Expression(n.Exp), func(expT vpr.Exp) vpr.Exp {
					slice := ctx.Slice()
					pos, info, errT := sliceMeta(n.Exp)
					return slice.Cap(expT, pos, info, errT)
				}), true
			}

		case *in.Slice:
			return e.sliceExpression(n, leafCtx, ctx)

		case *in.SequenceConversion:
			if t, ok := context.MatchSlice(ctx, n.Expr.GetTyp()); ok {
				pos, info, errT := sliceMeta(n)
				return util.FlatMap(ctx.Expression(n.Expr), func(baseT vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.CodeFuncAppPreconditionInContext(ctx,
						e.sliceToSeq(baseT, in.NewSliceT(t, theory.Exclusive), ctx, pos, info, errT),
						func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
							return reporting.NewLoadError(info).DueTo(reporting.NewInsufficientPermissionError(info))
						},
					)
				}), true
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// nilSliceWriter is Scala unit(withSrc(nilSlice(t)(ctx), exp)).
func (e *SliceEncoding) nilSliceWriter(t in.Type, exp in.Expr, ctx context.Context) util.CodeWriter[vpr.Exp] {
	pos, info, errT := sliceMeta(exp)
	return util.UnitWriter[util.CodeKind](vpr.Exp(e.nilSlice(t, ctx, pos, info, errT)))
}

// sliceExpression contains the in.Slice cases of Expression.
func (e *SliceEncoding) sliceExpression(n *in.Slice, leafCtx combinators.Context, ctx context.Context) (util.CodeWriter[vpr.Exp], bool) {
	// case exp @ in.Slice((base : in.Location) :: ctx.Array(_, _) / Shared, low, high, max, _)
	baseExpr, baseType := context.MatchTyped(n.Base)
	if base, ok := baseExpr.(in.Location); ok {
		typ, mode := context.MatchAddressability(baseType)
		if _, _, ok := context.MatchArray(ctx, typ); ok && mode == theory.Shared {
			return util.FlatMap(ctx.Reference(base), func(baseT vpr.Exp) util.CodeWriter[vpr.Exp] {
				unboxedBaseT := e.arrayEmb.Unbox(baseT, base.GetTyp().(*in.ArrayT), base, ctx)
				return sliceIndices(n, ctx, func(lowT, highT vpr.Exp, maxT *vpr.Exp) vpr.Exp {
					if maxT == nil {
						pos, info, errT := sliceMeta(n)
						return e.sliceFromArray(unboxedBaseT, lowT, highT, ctx, pos, info, errT)
					}
					pos, info, errT := sliceMeta(n)
					return e.fullSliceFromArray(unboxedBaseT, lowT, highT, *maxT, ctx, pos, info, errT)
				})
			}), true
		}
	}

	// case n@in.Slice(base :: ctx.*(t: in.ArrayT), low, high, max, _): the pointed-to type itself, not
	// its underlying type, has to be an array type.
	if pointee, ok := context.MatchStar(ctx, n.Base.GetTyp()); ok {
		if t, ok := pointee.(*in.ArrayT); ok {
			baseInfo := n.Base.GetInfo()
			derefBase := in.NewDeref(n.Base, in.NewPointerT(t, t.Addressability), baseInfo)
			nInfo := n.GetInfo()
			newSliceExpr := in.NewSlice(derefBase, n.Low, n.High, n.Max, t, nInfo)
			return util.MustApply(e.Expression(leafCtx), in.Expr(newSliceExpr)), true
		}
	}

	// case exp @ in.Slice((base : in.Expr) :: ctx.Slice(_), low, high, max, _)
	if _, ok := context.MatchSlice(ctx, n.Base.GetTyp()); ok {
		return util.FlatMap(ctx.Expression(n.Base), func(baseT vpr.Exp) util.CodeWriter[vpr.Exp] {
			return sliceIndices(n, ctx, func(lowT, highT vpr.Exp, maxT *vpr.Exp) vpr.Exp {
				if maxT == nil {
					pos, info, errT := sliceMeta(n)
					return e.sliceFromSlice(baseT, lowT, highT, ctx, pos, info, errT)
				}
				pos, info, errT := sliceMeta(n)
				return e.fullSliceFromSlice(baseT, lowT, highT, *maxT, ctx, pos, info, errT)
			})
		}), true
	}
	return util.CodeWriter[vpr.Exp]{}, false
}

// sliceIndices translates the low, high and optional max index of a slice expression, in this order.
func sliceIndices(n *in.Slice, ctx context.Context, yield func(lowT, highT vpr.Exp, maxT *vpr.Exp) vpr.Exp) util.CodeWriter[vpr.Exp] {
	return util.FlatMap(ctx.Expression(n.Low), func(lowT vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.FlatMap(ctx.Expression(n.High), func(highT vpr.Exp) util.CodeWriter[vpr.Exp] {
			var maxW *util.CodeWriter[vpr.Exp]
			if n.Max.Defined {
				w := ctx.Expression(n.Max.Value)
				maxW = &w
			}
			return util.Map(util.OptionWriter(maxW), func(maxT *vpr.Exp) vpr.Exp { return yield(lowT, highT, maxT) })
		})
	})
}

// Reference encodes the reference of an expression.
//
//	Ref[ (e: []T)[idx] ] -> slice_get(Ref[e], [idx])
func (e *SliceEncoding) Reference(leafCtx combinators.Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] {
	ctx := sliceContext(leafCtx)
	return rt.OrElse(func(x in.Location) (util.CodeWriter[vpr.Exp], bool) {
		op, expType := context.MatchTyped(x)
		exp, ok := op.(*in.IndexedExp)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		if _, ok := context.MatchSlice(ctx, exp.Base.GetTyp()); !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		if expType.GetAddressability() != theory.Shared {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		return util.FlatMap(ctx.Expression(exp.Base), func(baseT vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.Map(ctx.Expression(exp.Index), func(idxT vpr.Exp) vpr.Exp {
				slice := ctx.Slice()
				pos, info, errT := sliceMeta(exp)
				return slice.Loc(baseT, idxT, pos, info, errT)
			})
		}), true
	}, e.LeafTypeEncoding.Reference(leafCtx))
}

// Statement encodes the allocation of a new slice.
//
//	[r := make([]T, len, cap)] ->
//	  asserts 0 <= [len] && 0 <= [cap] && [len] <= [cap]
//	  var a [ []T ]
//	  inhales cap(a) == [cap]
//	  inhales len(a) == [len]
//	  inhales forall i: int :: {loc(a, i)} 0 <= i && i < [cap] ==> Footprint[ a[i] ]
//	  inhales forall i: int :: {loc(a, i)} 0 <= i && i < [len] ==> [ a[i] == dfltVal(T) ]
//	  r := a
//
//	R[ sliceLit(E) ] -> R[ arrayLit(E)[0:|E|] ]
func (e *SliceEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	ctx := sliceContext(leafCtx)
	return rt.OrElse(func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		switch n := x.(type) {
		case *in.MakeSlice:
			return e.makeSlice(n, ctx), true
		case *in.NewSliceLit:
			return e.newSliceLit(n, ctx), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}, e.LeafTypeEncoding.Statement(leafCtx))
}

// then is a Scala generator `_ <- w` that is followed by next.
func then[R any](w util.CodeWriter[util.Unit], next func() util.CodeWriter[R]) util.CodeWriter[R] {
	return util.FlatMap(w, func(util.Unit) util.CodeWriter[R] { return next() })
}

// makeSlice is the in.MakeSlice case of Statement.
func (e *SliceEncoding) makeSlice(makeStmt *in.MakeSlice, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	pos, info, errT := sliceMeta(makeStmt)
	stmtInfo := makeStmt.GetInfo()
	typeParam, lenArg := makeStmt.TypeParam.Elems, makeStmt.LenArg
	sliceT := in.NewSliceT(typeParam.WithAddressability(theory.Shared), theory.Exclusive)
	slice := in.NewLocalVar(freshName(ctx), sliceT, stmtInfo)
	vprSlice := ctx.Variable(slice)
	zero := func() vpr.Exp { return vpr.NewIntLit(big.NewInt(0), pos, info, errT) }
	inhale := func(exp vpr.Exp) util.CodeWriter[util.Unit] {
		return util.CodeWrite(vpr.NewInhale(exp, pos, info, errT))
	}

	// var a [ []T ]
	return util.CodeSeqn(then(util.CodeLocal(vprSlice), func() stmtWriter {
		capArg := lenArg
		if makeStmt.CapArg.Defined {
			capArg = makeStmt.CapArg.Value
		}
		return util.FlatMap(ctx.Expression(lenArg), func(vprLength vpr.Exp) stmtWriter {
			return util.FlatMap(ctx.Expression(capArg), func(vprCapacity vpr.Exp) stmtWriter {
				// Perform additional runtime checks of conditions that must be true when make is invoked, otherwise the program panics (according to the go spec)
				// asserts 0 <= [len] && 0 <= [cap] && [len] <= [cap]
				runtimeChecks := util.BigAnd([]vpr.Exp{
					vpr.NewLeCmp(zero(), vprLength, pos, info, errT),      // 0 <= len
					vpr.NewLeCmp(zero(), vprCapacity, pos, info, errT),    // 0 <= cap
					vpr.NewLeCmp(vprLength, vprCapacity, pos, info, errT), // len <= cap
				}, pos, info, errT)

				exhale := vpr.NewExhale(runtimeChecks, pos, info, errT)
				checks := then(util.CodeWrite(exhale), func() util.CodeWriter[util.Unit] {
					return util.CodeErrorT(func(err vpr.VerificationError) (reporting.VerificationError, bool) {
						failed, ok := err.(*vpr.ExhaleFailed)
                        if e.sourceMode{
                            // SliceEncoding.scala184: Source(info)
                            // is the pattern before the causedBy guard.
                            if !ok{return nil,false}
                            info,known:=reporting.Source(failed.OffendingNode())
                            if !known||!reporting.ScopedSourceCausedBy(failed,exhale){return nil,false}
                            return reporting.NewArrayMakePreconditionError(info),true
                        }
						if !ok || !reporting.CausedBy(failed, exhale) {
							return nil, false
						}
						info, ok := reporting.Source(failed.OffendingNode())
						if !ok {
							return nil, false
						}
						return reporting.NewArrayMakePreconditionError(info), true
					})
				})
				return then(checks, func() stmtWriter {
					// inhale forall i: int :: {loc(a, i)} 0 <= i && i < [cap] ==> Footprint[ a[i] ]
					return util.FlatMap(e.getCellPerms(ctx, slice, in.NewFullPerm(slice.GetInfo()), sliceBoundCap), func(footprintAssertion vpr.Exp) stmtWriter {
						return then(inhale(footprintAssertion), func() stmtWriter {
							lenExpr := in.NewLength(slice, stmtInfo)
							capExpr := in.NewCapacity(slice, stmtInfo)

							// inhale cap(a) == [cap]
							return util.FlatMap(ctx.Equal(capExpr, capArg, makeStmt), func(eqCap vpr.Exp) stmtWriter {
								return then(inhale(eqCap), func() stmtWriter {
									// inhale len(a) == [len]
									return util.FlatMap(ctx.Equal(lenExpr, lenArg, makeStmt), func(eqLen vpr.Exp) stmtWriter {
										return then(inhale(eqLen), func() stmtWriter {
											// inhale forall i: int :: {loc(a, i)} 0 <= i && i < [len] ==> [ a[i] == dfltVal(T) ]
											trigger := func(idx *vpr.LocalVar) []*vpr.Trigger {
												return []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{ctx.Slice().Loc(vprSlice.LocalVar(), idx, pos, info, errT)}, pos, info, errT)}
											}
											body := func(x *in.BoundVar) util.CodeWriter[vpr.Exp] {
												return ctx.Equal(in.NewIndexedExp(slice, x, sliceT, stmtInfo), in.NewDfltVal(typeParam.WithAddressability(theory.Exclusive), stmtInfo), makeStmt)
											}
											return util.FlatMap(boundedQuant(vprLength, trigger, body, makeStmt, ctx), func(eqValueAssertion *vpr.Forall) stmtWriter {
												return then(inhale(eqValueAssertion), func() stmtWriter {
													return ctx.Assignment(in.NewAssigneeVar(makeStmt.Target), slice, makeStmt)
												})
											})
										})
									})
								})
							})
						})
					})
				})
			})
		})
	}))
}

// newSliceLit is the in.NewSliceLit case of Statement.
func (e *SliceEncoding) newSliceLit(lit *in.NewSliceLit, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	pos, info, errT := sliceMeta(lit)
	litInfo := lit.GetInfo()
	litA := lit.AsArrayLit()
	tmp := in.NewLocalVar(freshName(ctx), litA.GetTyp().WithAddressability(theory.PointerBase), litInfo)
	tmpT := ctx.Variable(tmp)
	underlyingTyp := context.UnderlyingType(ctx, lit.GetTyp())

	return then(util.CodeLocal(tmpT), func() stmtWriter {
		return util.FlatMap(ctx.Allocation(tmp), func(initT vpr.Stmt) stmtWriter {
			return then(util.CodeWrite(initT), func() stmtWriter {
				return util.FlatMap(ctx.Equal(tmp, litA, lit), func(eq vpr.Exp) stmtWriter {
					return then(util.CodeWrite(vpr.NewInhale(eq, pos, info, errT)), func() stmtWriter {
						return ctx.Assignment(
							in.NewAssigneeVar(lit.Target),
							in.NewSlice(tmp, intLit(big.NewInt(0), litInfo), intLit(litA.Length, litInfo), in.ExprOpt{}, underlyingTyp, litInfo),
							lit,
						)
					})
				})
			})
		})
	})
}

// getCellPerms obtains permission to all cells of a slice:
//
//	getCellPerms[loc: []T] ->
//	    forall idx :: { loc(a, idx) } 0 <= idx < bound ==> Footprint[ loc[idx] ]
//	       where bound is len(l) if sliceBound = SliceBound.Len, and cap(l) otherwise.
func (e *SliceEncoding) getCellPerms(ctx context.Context, loc in.Expr, perm in.Expr, sb sliceBound) util.CodeWriter[vpr.Exp] {
	if _, ok := context.MatchSlice(ctx, loc.GetTyp()); !ok || !context.MatchPerm(ctx, perm.GetTyp()) {
		gobrautil.Violation(fmt.Sprintf("getCellPerm expected a slice and a perm expression, but instead got a %v and %v", loc, perm))
	}
	pos, info, errT := sliceMeta(loc)
	var bound in.Expr
	switch sb {
	case sliceBoundCap:
		bound = in.NewCapacity(loc, loc.GetInfo())
	case sliceBoundLen:
		bound = in.NewLength(loc, loc.GetInfo())
	}
	// As upstream, only the results are used; the data of these two writers is dropped.
	vprBound := ctx.Expression(bound).Res
	vprLoc := ctx.Expression(loc).Res
	trigger := func(idx *vpr.LocalVar) []*vpr.Trigger {
		return []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{ctx.Slice().Loc(vprLoc, idx, pos, info, errT)}, pos, info, errT)}
	}
	underlyingBaseTyp := context.UnderlyingType(ctx, loc.GetTyp())
	body := func(idx *in.BoundVar) util.CodeWriter[vpr.Exp] {
		return ctx.Footprint(in.NewIndexedExp(loc, idx, underlyingBaseTyp, loc.GetInfo()), perm)
	}
	return util.Map(boundedQuant(vprBound, trigger, body, loc, ctx), func(forall *vpr.Forall) vpr.Exp {
		// to eliminate nested quantified permissions, which are not supported by the silver ast.
		return util.BigAnd(vpr.QuantifiedPermissions.DesugarSourceQuantifiedPermissionSyntax(forall), pos, info, errT)
	})
}

// boundedQuant returns: Forall idx :: {'trigger'(idx)} 0 <= idx && idx < 'bound' => ['body'(idx)].
func boundedQuant(
	bound vpr.Exp,
	trigger func(idx *vpr.LocalVar) []*vpr.Trigger,
	body func(idx *in.BoundVar) util.CodeWriter[vpr.Exp],
	src in.Node,
	ctx context.Context,
) util.CodeWriter[*vpr.Forall] {
	pos, info, errT := sliceMeta(src)
	idx := in.NewBoundVar(freshName(ctx), in.NewIntT(theory.Exclusive, gobrautil.UnboundedInteger), src.GetInfo())
	vIdx := ctx.Variable(idx)
	return util.Map(util.CodePure(body(idx)), func(vBody vpr.Exp) *vpr.Forall {
		return vpr.NewForall(
			[]*vpr.LocalVarDecl{vIdx},
			trigger(vIdx.LocalVar()),
			vpr.NewImplies(boundaryCondition(vIdx.LocalVar(), bound, src), vBody, pos, info, errT),
			pos, info, errT,
		)
	})
}

// boundaryCondition returns: 0 <= 'base' && 'base' < 'bound'.
func boundaryCondition(base vpr.Exp, bound vpr.Exp, src in.Node) vpr.Exp {
	pos, info, errT := sliceMeta(src)
	return vpr.NewAnd(
		vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), pos, info, errT), base, pos, info, errT),
		vpr.NewLtCmp(base, bound, pos, info, errT),
		pos, info, errT,
	)
}

// construct is an application of the "sconstruct[`typ`](...)" Viper function.
func (e *SliceEncoding) construct(typ vpr.Type, base, offset, length, capacity vpr.Exp, ctx context.Context, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	return e.constructGenerator.Apply([]vpr.Exp{base, offset, length, capacity}, typ)(pos, info, errT)(ctx)
}

// fullSliceFromArray is an application of the "sfullSliceFromArray" Viper function.
func (e *SliceEncoding) fullSliceFromArray(base, i, j, k vpr.Exp, ctx context.Context, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	typ := base.Typ().(*vpr.DomainType).TypeArguments()[0]
	return e.fullSliceFromArrayGen.Apply([]vpr.Exp{base, i, j, k}, typ)(pos, info, errT)(ctx)
}

// fullSliceFromSlice is an application of the "sfullSliceFromSlice" Viper function.
func (e *SliceEncoding) fullSliceFromSlice(base, i, j, k vpr.Exp, ctx context.Context, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	typ := base.Typ().(*vpr.DomainType).TypeArguments()[0]
	return e.fullSliceFromSliceGen.Apply([]vpr.Exp{base, i, j, k}, typ)(pos, info, errT)(ctx)
}

// nilSlice gives the 'nil' slice of inner type `typ`.
func (e *SliceEncoding) nilSlice(typ in.Type, ctx context.Context, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	return e.nilSliceGen.Apply(nil, typeKey[in.Type]{typ})(pos, info, errT)(ctx)
}

// sliceFromArray is an application of the "ssliceFromArray" Viper function.
func (e *SliceEncoding) sliceFromArray(base, i, j vpr.Exp, ctx context.Context, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	typ := base.Typ().(*vpr.DomainType).TypeArguments()[0]
	return e.sliceFromArrayGen.Apply([]vpr.Exp{base, i, j}, typ)(pos, info, errT)(ctx)
}

// sliceToSeq is an application of the "ssliceToSeq" Viper function.
func (e *SliceEncoding) sliceToSeq(base vpr.Exp, typ *in.SliceT, ctx context.Context, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	return e.sliceToSeqGen.Apply([]vpr.Exp{base}, typeKey[*in.SliceT]{typ})(pos, info, errT)(ctx)
}

// sliceFromSlice is an application of the "ssliceFromSlice" Viper function.
func (e *SliceEncoding) sliceFromSlice(base, i, j vpr.Exp, ctx context.Context, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.FuncApp {
	typ := base.Typ().(*vpr.DomainType).TypeArguments()[0]
	return e.sliceFromSliceGen.Apply([]vpr.Exp{base, i, j}, typ)(pos, info, errT)(ctx)
}

// genConstruct generates the "sconstruct" Viper function supporting the domain of Slices,
// which is the constructor for Slices:
//
//	function sconstruct(a : Array[T], offset : Int, len : Int, cap : Int) : Slice[T]
//	  requires 0 <= offset
//	  requires 0 <= len
//	  requires len <= cap
//	  requires offset + cap <= alen(a)
//	  ensures sarray(result) == a
//	  ensures soffset(result) == offset
//	  ensures slen(result) == len
//	  ensures scap(result) == cap
//	  decreases _
func (e *SliceEncoding) genConstruct(typ vpr.Type, ctx context.Context) *vpr.Function {
	// declarations
	aDecl := vpr.NewLocalVarDecl("a", ctx.Array().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	offsetDecl := vpr.NewLocalVarDecl("offset", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	lenDecl := vpr.NewLocalVarDecl("len", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	capDecl := vpr.NewLocalVarDecl("cap", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// preconditions
	pre1 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), offsetDecl.LocalVar(), pos, info, errT)
	}, "Slice offset might be negative")
	pre2 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), lenDecl.LocalVar(), pos, info, errT)
	}, "Slice length might be negative")
	pre3 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(lenDecl.LocalVar(), capDecl.LocalVar(), pos, info, errT)
	}, "Slice length might exceed capacity")
	pre4 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewAdd(offsetDecl.LocalVar(), capDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx.Array().Len(aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), pos, info, errT)
	}, "Slice capacity might exceed the capacity of the underlying array")
	pre5 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	result := vpr.NewResult(ctx.Slice().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post1 := vpr.NewEqCmp(ctx.Slice().Array(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post2 := vpr.NewEqCmp(ctx.Slice().Offset(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), offsetDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post3 := vpr.NewEqCmp(ctx.Slice().Len(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), lenDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post4 := vpr.NewEqCmp(ctx.Slice().Cap(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), capDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.SliceConstruct, names.SerializeType(typ)),
		[]*vpr.LocalVarDecl{aDecl, offsetDecl, lenDecl, capDecl},
		ctx.Slice().Typ(typ),
		[]vpr.Exp{pre1, pre2, pre3, pre4, pre5},
		[]vpr.Exp{post1, post2, post3, post4},
		rt.None[vpr.Exp](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genFullSliceFromArray generates the "sfullSliceFromArray" Viper function:
//
//	function sfullSliceFromArray(a : Array[T], i : Int, j : Int, k : Int) : Slice[T]
//	  requires 0 <= i && i <= j && j <= k && k <= alen(a)
//	  ensures soffset(result) == i
//	  ensures slen(result) == j - i
//	  ensures scap(result) == k - i
//	  ensures sarray(result) == a
//	  decreases _
//	{
//	  sconstruct(a, i, j - i, k - i)
//	}
func (e *SliceEncoding) genFullSliceFromArray(typ vpr.Type, ctx context.Context) *vpr.Function {
	aDecl := vpr.NewLocalVarDecl("a", ctx.Array().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	iDecl := vpr.NewLocalVarDecl("i", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	jDecl := vpr.NewLocalVarDecl("j", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	kDecl := vpr.NewLocalVarDecl("k", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// preconditions
	pre1 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might be negative")
	pre2 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(iDecl.LocalVar(), jDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might exceed the high bound")
	pre3 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(jDecl.LocalVar(), kDecl.LocalVar(), pos, info, errT)
	}, "The high bound of the slice might exceed the max bound")
	pre4 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(kDecl.LocalVar(), ctx.Array().Len(aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), pos, info, errT)
	}, "The max bound of the slice might exceed the array capacity")
	pre5 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	result := vpr.NewResult(ctx.Slice().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post1 := vpr.NewEqCmp(ctx.Slice().Offset(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post2 := vpr.NewEqCmp(ctx.Slice().Len(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(jDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post3 := vpr.NewEqCmp(ctx.Slice().Cap(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(kDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post4 := vpr.NewEqCmp(ctx.Slice().Array(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// function body
	body := e.construct(typ, aDecl.LocalVar(), iDecl.LocalVar(),
		vpr.NewSub(jDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		vpr.NewSub(kDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	fnBody := rt.None[vpr.Exp]()
	if generateFunctionBodies {
		fnBody = rt.Some[vpr.Exp](body)
	}
	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.FullSliceFromArray, names.SerializeType(typ)),
		[]*vpr.LocalVarDecl{aDecl, iDecl, jDecl, kDecl},
		ctx.Slice().Typ(typ),
		[]vpr.Exp{pre1, pre2, pre3, pre4, pre5},
		[]vpr.Exp{post1, post2, post3, post4},
		fnBody,
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genFullSliceFromSlice generates the "sfullSliceFromSlice" Viper function:
//
//	function sfullSliceFromSlice(s : Slice[T], i : Int, j : Int, k : Int) : Slice[T]
//	  requires 0 <= i && i <= j && j <= k && k <= scap(s)
//	  ensures soffset(result) == soffset(s) + i
//	  ensures slen(result) == j - i
//	  ensures scap(result) == k - i
//	  ensures sarray(result) == sarray(s)
//	  decreases _
//	{
//	  sfullSliceFromArray(sarray(s), soffset(s) + i, soffset(s) + j, soffset(s) + k)
//	}
func (e *SliceEncoding) genFullSliceFromSlice(typ vpr.Type, ctx context.Context) *vpr.Function {
	sDecl := vpr.NewLocalVarDecl("s", ctx.Slice().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	iDecl := vpr.NewLocalVarDecl("i", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	jDecl := vpr.NewLocalVarDecl("j", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	kDecl := vpr.NewLocalVarDecl("k", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// preconditions
	pre1 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might be negative")
	pre2 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(iDecl.LocalVar(), jDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might exceed the high bound")
	pre3 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(jDecl.LocalVar(), kDecl.LocalVar(), pos, info, errT)
	}, "The high bound of the slice might exceed the max bound")
	pre4 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(kDecl.LocalVar(), ctx.Slice().Cap(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), pos, info, errT)
	}, "The max bound of the slice might exceed the capacity")
	pre5 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	result := vpr.NewResult(ctx.Slice().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post1 := vpr.NewEqCmp(ctx.Slice().Offset(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewAdd(ctx.Slice().Offset(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post2 := vpr.NewEqCmp(ctx.Slice().Len(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(jDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post3 := vpr.NewEqCmp(ctx.Slice().Cap(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(kDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post4 := vpr.NewEqCmp(ctx.Slice().Array(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx.Slice().Array(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// function body
	offset := ctx.Slice().Offset(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	body := e.fullSliceFromArray(
		ctx.Slice().Array(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		vpr.NewAdd(offset, iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		vpr.NewAdd(offset, jDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		vpr.NewAdd(offset, kDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		ctx,
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)

	fnBody := rt.None[vpr.Exp]()
	if generateFunctionBodies {
		fnBody = rt.Some[vpr.Exp](body)
	}
	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.FullSliceFromSlice, names.SerializeType(typ)),
		[]*vpr.LocalVarDecl{sDecl, iDecl, jDecl, kDecl},
		ctx.Slice().Typ(typ),
		[]vpr.Exp{pre1, pre2, pre3, pre4, pre5},
		[]vpr.Exp{post1, post2, post3, post4},
		fnBody,
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genSliceFromArray generates the "ssliceFromArray" Viper function used for array slicing
// expressions "a[i:j]" (without a capacity argument):
//
//	function ssliceFromArray(a : Array[T], i : Int, j : Int) : Slice[T]
//	  requires 0 <= i && i <= j && j <= alen(a)
//	  ensures soffset(result) == i
//	  ensures slen(result) == j - i
//	  ensures scap(result) == alen(a) - i
//	  ensures sarray(result) == a
//	  decreases _
//	{
//	  sfullSliceFromArray(a, i, j, alen(a))
//	}
func (e *SliceEncoding) genSliceFromArray(typ vpr.Type, ctx context.Context) *vpr.Function {
	aDecl := vpr.NewLocalVarDecl("a", ctx.Array().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	iDecl := vpr.NewLocalVarDecl("i", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	jDecl := vpr.NewLocalVarDecl("j", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// preconditions
	pre1 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might be negative")
	pre2 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(iDecl.LocalVar(), jDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might exceed the high bound")
	pre3 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(jDecl.LocalVar(), ctx.Array().Len(aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), pos, info, errT)
	}, "The high bound of the slice might exceed the array capacity")
	pre4 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	result := vpr.NewResult(ctx.Slice().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post1 := vpr.NewEqCmp(ctx.Slice().Offset(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post2 := vpr.NewEqCmp(ctx.Slice().Len(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(jDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post3 := vpr.NewEqCmp(ctx.Slice().Cap(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(ctx.Array().Len(aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post4 := vpr.NewEqCmp(ctx.Slice().Array(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// function body
	body := e.fullSliceFromArray(aDecl.LocalVar(), iDecl.LocalVar(), jDecl.LocalVar(), ctx.Array().Len(aDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	fnBody := rt.None[vpr.Exp]()
	if generateFunctionBodies {
		fnBody = rt.Some[vpr.Exp](body)
	}
	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.SliceFromArray, names.SerializeType(typ)),
		[]*vpr.LocalVarDecl{aDecl, iDecl, jDecl},
		ctx.Slice().Typ(typ),
		[]vpr.Exp{pre1, pre2, pre3, pre4},
		[]vpr.Exp{post1, post2, post3, post4},
		fnBody,
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genSliceFromSlice generates the "ssliceFromSlice" Viper function used for slicing
// expressions "s[i:k]" where the base "s" is a slice itself:
//
//	function ssliceFromSlice(s : Slice[T], i : Int, j : Int) : Slice[T]
//	  requires 0 <= i && i <= j && j <= scap(s)
//	  ensures soffset(result) == soffset(s) + i
//	  ensures slen(result) == j - i
//	  ensures scap(result) == scap(s) - i
//	  ensures sarray(result) == sarray(s)
//	  decreases _
//	{
//	  sfullSliceFromSlice(s, i, j, scap(s))
//	}
func (e *SliceEncoding) genSliceFromSlice(typ vpr.Type, ctx context.Context) *vpr.Function {
	sDecl := vpr.NewLocalVarDecl("s", ctx.Slice().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	iDecl := vpr.NewLocalVarDecl("i", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	jDecl := vpr.NewLocalVarDecl("j", vpr.Int, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// preconditions
	pre1 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might be negative")
	pre2 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(iDecl.LocalVar(), jDecl.LocalVar(), pos, info, errT)
	}, "The low bound of the slice might exceed the high bound")
	pre3 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewLeCmp(jDecl.LocalVar(), ctx.Slice().Cap(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), pos, info, errT)
	}, "The high bound of the slice might exceed the capacity")
	pre4 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	result := vpr.NewResult(ctx.Slice().Typ(typ), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post1 := vpr.NewEqCmp(ctx.Slice().Offset(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewAdd(ctx.Slice().Offset(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post2 := vpr.NewEqCmp(ctx.Slice().Len(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(jDecl.LocalVar(), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post3 := vpr.NewEqCmp(ctx.Slice().Cap(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewSub(ctx.Slice().Cap(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), iDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post4 := vpr.NewEqCmp(ctx.Slice().Array(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx.Slice().Array(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// function body
	body := e.fullSliceFromSlice(sDecl.LocalVar(), iDecl.LocalVar(), jDecl.LocalVar(), ctx.Slice().Cap(sDecl.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	fnBody := rt.None[vpr.Exp]()
	if generateFunctionBodies {
		fnBody = rt.Some[vpr.Exp](body)
	}
	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.SliceFromSlice, names.SerializeType(typ)),
		[]*vpr.LocalVarDecl{sDecl, iDecl, jDecl},
		ctx.Slice().Typ(typ),
		[]vpr.Exp{pre1, pre2, pre3, pre4},
		[]vpr.Exp{post1, post2, post3, post4},
		fnBody,
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genSliceToSeq generates the "ssliceToSeq" Viper function that converts a slice into the
// (mathematical) sequence of the values stored in the first `slen(s)` cells of the slice.
// Read access to the cells of the slice is required, as the result depends on the heap.
//
//	function ssliceToSeq(s : Slice[T]) : Seq[T]
//	  requires forall i : Int :: { sloc(s, i) } 0 <= i && i < slen(s) ==> Footprint[ s[i], wildcard ]
//	  ensures |result| == slen(s)
//	  ensures forall i : Int :: { result[i] } { sloc(s, i) } 0 <= i && i < slen(s) ==> [ result[i] === s[i] ]
//	  decreases _
func (e *SliceEncoding) genSliceToSeq(key typeKey[*in.SliceT], ctx context.Context) *vpr.Function {
	sliceT := key.typ
	src := reporting.ParserInternalSingleton
	seqT := sliceT.Sequence()
	vSeqT := ctx.Typ(seqT)
	vResult := vpr.NewResult(vSeqT, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// the name of the argument does not matter because it is the only argument
	s := in.NewLocalVar("s", sliceT, src)
	vSDecl := ctx.Variable(s)
	vS := vSDecl.LocalVar()
	// the name does not matter because all of its occurrences are replaced by `vpr.Result`
	res := in.NewLocalVar("res", seqT, src)
	withResult := func(x vpr.Exp) vpr.Exp {
		return rt.As[vpr.Exp](x.Transform(func(n vpr.Node) (vpr.Node, bool) {
			if v, ok := n.(*vpr.LocalVar); ok && v.Name() == res.Id {
				return vResult, true
			}
			return n, false
		}, vpr.Traverse.Innermost()))
	}

	// preconditions
	// Scala: val pre1 = pure(getCellPerms(ctx)(s, in.WildcardPerm(src), SliceBound.Len))(ctx).res
	pre1 := util.CodePure(e.getCellPerms(ctx, s, in.NewWildcardPerm(src), sliceBoundLen)).Res
	pre2 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	post1 := vpr.NewEqCmp(vpr.NewSeqLength(vResult, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx.Slice().Len(vS, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	idx := in.NewBoundVar("i", in.NewIntT(theory.Exclusive, gobrautil.UnboundedInteger), src)
	vIdxDecl := ctx.Variable(idx)
	vIdx := vIdxDecl.LocalVar()
	// `ctx.Equal` is the encoding of ghost equality (`===`), not of Go equality (`==`), which is
	// encoded by `ctx.GoEqual`. Ghost equality is the right choice here because the elements of the
	// resulting sequence are the values stored in the slice; using Go equality would, e.g., relate
	// no sequence at all to a slice of floats that stores a NaN.
	// Scala: val elemEq = withResult(pure(ctx.equal(...)(s))(ctx).res)
	elemEq := withResult(util.CodePure(ctx.Equal(in.NewIndexedExp(res, idx, seqT, src), in.NewIndexedExp(s, idx, sliceT, src), s)).Res)
	post2 := vpr.NewForall(
		[]*vpr.LocalVarDecl{vIdxDecl},
		[]*vpr.Trigger{
			vpr.NewTrigger([]vpr.Exp{vpr.NewSeqIndex(vResult, vIdx, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
			vpr.NewTrigger([]vpr.Exp{ctx.Slice().Loc(vS, vIdx, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		},
		vpr.NewImplies(boundaryCondition(vIdx, ctx.Slice().Len(vS, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), s), elemEq, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)

	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.SliceToSequence, names.SerializeType(sliceT.Elems)),
		[]*vpr.LocalVarDecl{vSDecl},
		vSeqT,
		[]vpr.Exp{pre1, pre2},
		[]vpr.Exp{post1, post2},
		rt.None[vpr.Exp](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genNilSlice generates the "nilSlice" Viper function that represents the nil slice of the
// specified type:
//
//	function nilSlice() : Slice[T]
//	  ensures soffset(result) == 0
//	  ensures slen(result) == 0
//	  ensures scap(result) == 0
//	  ensures sarray(result) == defaultArray[T]()
//	  decreases _
//	{
//	  sconstruct(defaultArray[T](), 0, 0, 0)
//	}
func (e *SliceEncoding) genNilSlice(key typeKey[in.Type], ctx context.Context) *vpr.Function {
	typ := key.typ
	// translate type
	typT := ctx.Typ(typ)
	sliceTypT := ctx.Slice().Typ(typT)

	// get default shared array of type `typ`
	arrayT := in.NewArrayT(big.NewInt(1), typ, theory.Shared)
	dfltArray := in.NewDfltVal(arrayT, reporting.ParserInternalSingleton)
	dfltArrayT := e.arrayEmb.Unbox(ctx.Expression(dfltArray).Res, arrayT, dfltArray, ctx)

	// preconditions
	pre1 := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")

	// postconditions
	result := vpr.NewResult(sliceTypT, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post1 := vpr.NewEqCmp(ctx.Slice().Offset(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post2 := vpr.NewEqCmp(ctx.Slice().Len(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post3 := vpr.NewEqCmp(ctx.Slice().Cap(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	post4 := vpr.NewEqCmp(ctx.Slice().Array(result, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), dfltArrayT, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	// function body
	body := e.construct(typT, dfltArrayT, vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), ctx, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)

	fnBody := rt.None[vpr.Exp]()
	if generateFunctionBodies {
		fnBody = rt.Some[vpr.Exp](body)
	}
	return vpr.NewFunction(
		fmt.Sprintf("%s_%s", names.SliceDefaultFunc, names.SerializeType(typ)),
		nil,
		sliceTypT,
		[]vpr.Exp{pre1},
		[]vpr.Exp{post1, post2, post3, post4},
		fnBody,
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}
