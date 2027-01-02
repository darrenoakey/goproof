// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/arrays/ArrayEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewArrayEncoding passes this
//     encoding as Self so that they see ArrayEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns, the
//     array components and the translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Array(len, t) / m` is context.MatchArray(ctx, e.GetTyp()) together with
//     e.GetTyp().GetAddressability(). `ctx.*(t: in.ArrayT)` is matchPointerToArray.
//   - A Scala case that does not match falls through to the later cases. The case for shared locations
//     therefore follows the type switch in Expression: a shared index expression must reach it.
package arrays

import (
	"fmt"
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/library/embeddings"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ComponentParameter is the parameter of array components
// (Scala case class ArrayEncoding.ComponentParameter(len, elemT) extends EmbeddingParameter).
type ComponentParameter struct {
	Len        *big.Int
	ElemT      in.Type
	serialized string
}

var _ embeddings.EmbeddingParameter = (*ComponentParameter)(nil)

// NewComponentParameter computes the serialized form as in the Scala override val serialize.
func NewComponentParameter(length *big.Int, elemT in.Type) *ComponentParameter {
	return &ComponentParameter{
		Len:        length,
		ElemT:      elemT,
		serialized: fmt.Sprintf("%s_%s", length.String(), names.SerializeType(elemT)),
	}
}

// Serialize is Scala `serialize`.
func (p *ComponentParameter) Serialize() string { return p.serialized }

// Equals is the case-class equality over (len, elemT). The function generators compare their
// arguments with rt.Equal, which uses it.
func (p *ComponentParameter) Equals(other any) bool {
	o, ok := other.(*ComponentParameter)
	return ok && p.Len.Cmp(o.Len) == 0 && in.EqualTypes(p.ElemT, o.ElemT)
}

// HashCode is consistent with Equals: equal parameters have equal serializations.
func (p *ComponentParameter) HashCode() int32 { return rt.Hash(p.serialized) }

// ArrayT is Scala def arrayT(addressability) = in.ArrayT(len, elemT, addressability).
func (p *ComponentParameter) ArrayT(addressability theory.Addressability) *in.ArrayT {
	return in.NewArrayT(p.Len, p.ElemT, addressability)
}

// cptParam computes the component parameter; the Scala context argument is unused.
func cptParam(length *big.Int, elemT in.Type) *ComponentParameter {
	return NewComponentParameter(length, elemT)
}

// arrayTrigger is Scala vpr.LocalVar => Seq[vpr.Trigger].
type arrayTrigger = func(vIdx *vpr.LocalVar) []*vpr.Trigger

// copyResult is the Scala tuple (in.LocalVar, vpr.LocalVar => Seq[vpr.Trigger]).
type copyResult struct {
	x       *in.LocalVar
	trigger arrayTrigger
}

// ArrayEncoding is the Scala class ArrayEncoding extends TypeEncoding with SharedArrayEmbedding.
type ArrayEncoding struct {
	combinators.TypeEncoding

	ex ExclusiveArrayComponent
	sh SharedArrayComponent

	conversionFunc context.FunctionGenerator[*ComponentParameter]
	exDfltFunc     context.FunctionGenerator[*ComponentParameter]
}

var (
	_ combinators.TypeEncoding = (*ArrayEncoding)(nil)
	_ SharedArrayEmbedding     = (*ArrayEncoding)(nil)
)

// NewArrayEncoding mirrors `new ArrayEncoding`.
func NewArrayEncoding() *ArrayEncoding {return newArrayEncoding(false)}

// Dormant named owner construction of both source embedding owners and
// the three source FunctionGenerator Maps. Config binding remains separate.
func NewScopedSourceArrayEncoding()*ArrayEncoding{return newArrayEncoding(true)}

func newArrayEncoding(sourceMode bool)*ArrayEncoding{
	e := &ArrayEncoding{
		ex: newExclusiveArrayComponentImpl(sourceMode),
		sh: newSharedArrayComponentImpl(sourceMode),
	}
	e.TypeEncoding = &combinators.TypeEncodingImpl{Self: e}
	e.conversionFunc = newArrayFunctionGenerator(sourceMode,e.genConversionFunc)
	e.exDfltFunc = newArrayFunctionGenerator(sourceMode,e.genExDfltFunc)
	return e
}

// arrayContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func arrayContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("array encoding applied to an incomplete translator context")
	}
	return ctx
}

// arrayMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func arrayMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// matchPointerToArray is the Scala pattern `ctx.*(t: in.ArrayT)`: the pointed-to type itself, not its
// underlying type, has to be an array type.
func matchPointerToArray(ctx context.Context, typ in.Type) (*in.ArrayT, bool) {
	pointee, ok := context.MatchStar(ctx, typ)
	if !ok {
		return nil, false
	}
	t, ok := pointee.(*in.ArrayT)
	return t, ok
}

// Finalize mirrors override def finalize(addMemberFn).
func (e *ArrayEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.ex.Finalize(addMemberFn)
	e.sh.Finalize(addMemberFn)
	e.conversionFunc.Finalize(addMemberFn)
	e.exDfltFunc.Finalize(addMemberFn)
}

// Box is boxing in the context of the shared-array domain.
func (e *ArrayEncoding) Box(arg vpr.Exp, typ *in.ArrayT, src in.Node, ctx context.Context) vpr.Exp {
	return e.sh.Box(arg, cptParam(typ.Length, typ.Elems), src, ctx)
}

// Unbox is unboxing in the context of the shared-array domain.
func (e *ArrayEncoding) Unbox(arg vpr.Exp, typ *in.ArrayT, src in.Node, ctx context.Context) vpr.Exp {
	return e.sh.Unbox(arg, cptParam(typ.Length, typ.Elems), src, ctx)
}

// Typ translates a type into a Viper type.
func (e *ArrayEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
    return &arrayTypPartialFunction{encoding:e,ctx:arrayContext(leafCtx)}
}

// ArrayEncoding.scala:69–76, TypePatterns.scala:28–30,101–105.
// A case-literal ApplyOrElse executes / and ctx.Array only once and retains
// their successful bindings through the selected component Typ body.
type arrayTypPartialFunction struct {
    encoding *ArrayEncoding
    ctx context.Context
}
func (p *arrayTypPartialFunction) match(x in.Type) (*big.Int,in.Type,theory.Addressability,bool) {
    t,m:=context.MatchAddressability(x)
    length,elem,ok:=context.MatchArray(p.ctx,t)
    return length,elem,m,ok
}
func (p *arrayTypPartialFunction) IsDefinedAt(x in.Type) bool {
    _,_,_,ok:=p.match(x)
    return ok
}
func (p *arrayTypPartialFunction) ApplyOrElse(x in.Type,fallback func(in.Type)vpr.Type) vpr.Type {
    length,elem,m,ok:=p.match(x)
    if !ok{return fallback(x)}
    vti:=cptParam(length,elem)
    if m==theory.Exclusive {return p.encoding.ex.Typ(vti,p.ctx)}
    return p.encoding.sh.Typ(vti,p.ctx)
}
func (p *arrayTypPartialFunction) Apply(x in.Type) vpr.Type {
    return p.ApplyOrElse(x,func(y in.Type)vpr.Type{panic(rt.NewMatchError(y))})
}
func (p *arrayTypPartialFunction) Lift() func(in.Type)(vpr.Type,bool) {
    return func(x in.Type)(vpr.Type,bool) {
        defined:=true
        result:=p.ApplyOrElse(x,func(in.Type)vpr.Type{defined=false;return nil})
        return result,defined
    }
}

// Assignment encodes an assignment.
// The first and second argument is the left-hand side and right-hand side, respectively.
//
// To avoid conflicts with other encodings, an encoding for type T
// should be defined at the following left-hand sides:
// (1) exclusive variables of type T
// (2) exclusive operations on type T (e.g. a field access for structs)
// (3) shared expressions of type T
// In particular, being defined at shared operations on type T causes conflicts with (3)
//
// Super implements:
//
//	[v: T° = rhs] -> VAR[v] = [rhs]
//	[loc: T@ = rhs] -> exhale Footprint[loc]; inhale Footprint[loc] && [loc == rhs]
//
//	[(e: [n]T°)[idx] = rhs] -> [ e = e[idx := rhs] ]
func (e *ArrayEncoding) Assignment(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	ctx := arrayContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple3[in.Assignee, in.Expr, in.Node]) (util.CodeWriter[vpr.Stmt], bool) {
		rhs, src := x.F2, x.F3
		indexed, ok := in.AssigneeOp(x.F1).(*in.IndexedExp)
		if !ok || indexed.GetTyp().GetAddressability() != theory.Exclusive {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		if _, _, ok := context.MatchArray(ctx, indexed.Base.GetTyp()); !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		update := in.NewArrayUpdate(indexed.Base, indexed.Index, rhs, src.GetInfo())
		return ctx.Assignment(in.AssigneeOf(indexed.Base), update, src), true
	}, e.TypeEncoding.Assignment(leafCtx))
}

// Equal encodes the comparison of two expressions.
// The first and second argument is the left-hand side and right-hand side, respectively.
// An encoding for type T should be defined at left-hand sides of type T and exclusive *T.
// (Except the encoding of pointer types, which is not defined at exclusive *T to avoid a conflict).
//
// The default implements:
//
//	[lhs: T == rhs: T] -> [lhs] == [rhs]
//	[lhs: *T° == rhs: *T] -> [lhs] == [rhs]
//
//	[lhs: [n]T == rhs: [n]T] -> let x = lhs, y = rhs in Forall idx :: {trigger} 0 <= idx < n ==> [ x[idx] == y[idx] ]
//	    where trigger = array_get(x, idx, n), array_get(y, idx, n)
func (e *ArrayEncoding) Equal(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	ctx := arrayContext(leafCtx)
	return rt.OrElse(func(args rt.Tuple3[in.Expr, in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		lhs, rhs, src := args.F1, args.F2, args.F3
		length, _, ok := context.MatchArray(ctx, lhs.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		length2, _, ok := context.MatchArray(ctx, rhs.GetTyp())
		if !ok || length.Cmp(length2) != 0 {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		return util.FlatMap(e.copyArray(lhs, ctx), func(x copyResult) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(e.copyArray(rhs, ctx), func(y copyResult) util.CodeWriter[vpr.Exp] {
				typLhs := context.UnderlyingType(ctx, lhs.GetTyp())
				typRhs := context.UnderlyingType(ctx, rhs.GetTyp())
				trigger := func(idx *vpr.LocalVar) []*vpr.Trigger {
					return append(x.trigger(idx), y.trigger(idx)...)
				}
				body := func(idx *in.BoundVar) util.CodeWriter[vpr.Exp] {
					return ctx.Equal(in.NewIndexedExp(x.x, idx, typLhs, src.GetInfo()), in.NewIndexedExp(y.x, idx, typRhs, src.GetInfo()), src)
				}
				return util.Map(e.boundedQuant(length, trigger, body, src, ctx), func(res *vpr.Forall) vpr.Exp { return res })
			})
		}), true
	}, e.TypeEncoding.Equal(leafCtx))
}

// Low encodes `low(e)` by elements, as Equal. The length is part of the type.
//
//	[low(e: [n]T)] -> [ forall idx :: {e[idx]} !(0 <= idx < n) || low(e[idx]) ]
func (e *ArrayEncoding) Low(leafCtx combinators.Context) rt.PF[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	ctx := arrayContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple2[in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		exp, src := x.F1, x.F2
		length, _, ok := context.MatchArray(ctx, exp.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		info := src.GetInfo()
		idx := in.NewBoundVar(freshName(ctx), indexType(), info)
		elem := in.NewIndexedExp(exp, idx, context.UnderlyingType(ctx, exp.GetTyp()), info)
		inRange := in.NewAnd(in.NewAtMostCmp(intLit(big.NewInt(0), info), idx, info), in.NewLessCmp(idx, intLit(length, info), info), info)
		return ctx.Expression(in.NewPureForall(
			[]*in.BoundVar{idx},
			[]*in.Trigger{in.NewTrigger([]in.TriggerExpr{elem}, info)},
			in.NewOr(in.NewNegation(inRange, info), in.NewLow(elem, info), info),
			info,
		)), true
	}, e.TypeEncoding.Low(leafCtx))
}

// indexType is Scala in.IntT(Exclusive); intLit is in.IntLit(v)(info). Both use the default arguments.
func indexType() *in.IntT { return in.NewIntT(theory.Exclusive, gobrautil.UnboundedInteger) }

func intLit(v *big.Int, info reporting.ParserInfo) *in.IntLit {
	return in.NewIntLit(v, gobrautil.UnboundedInteger, gobrautil.Decimal, info)
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
// (2) shared expression of type T
// Super implements exclusive variables and constants with Variable and globalVar, respectively.
//
//	R[ (e: [n]T)[idx] ] -> ex_array_get([e], [idx], n)
//	R[ (base: [n]T)[idx = e] ] -> ex_array_upd([base], [idx], [e])
//	R[ dflt([n]T) ] -> arrayDefault()
//	R[ arrayLit(E) ] -> create_ex_array( [e] | e in E )
//	R[ len(e: [n]T@°) ] -> ex_array_length([e])
//	R[ len(e: [n]T@) ] -> sh_array_length(Ref[e])
//	R[ len(e: *[n]T) ] -> sh_array_length(Ref[*e])
//	R[ cap(e: [n]T@°) ] -> ex_array_length([e])
//	R[ cap(e: [n]T@) ] -> sh_array_length(Ref[e])
//	R[ cap(e: *[n]T) ] -> sh_array_length(Ref[*e])
//	R[ seq(e: [n]T°) ] -> ex_array_toSeq([e])
//	R[ seq(e: [n]T@) ] -> ex_array_toSeq(arrayConversion(Ref[e]))
//	R[ set(e: [n]T) ] -> seqToSet(ex_array_toSeq([e]))
//	R[ mset(e: [n]T) ] -> seqToMultiset(ex_array_toSeq([e]))
//	R[ x in (e: [n]T) ] -> [x] in ex_array_toSeq([e])
//	R[ x # (e: [n]T) ] -> [x] # ex_array_toSeq([e])
//	R[ loc: ([n]T)@ ] -> arrayConversion(L[loc])
func (e *ArrayEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := arrayContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.IndexedExp:
			if length, t, ok := context.MatchArray(ctx, n.Base.GetTyp()); ok && n.GetTyp().GetAddressability() == theory.Exclusive {
				return util.FlatMap(ctx.Expression(n.Base), func(vBase vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(ctx.Expression(n.Index), func(vIdx vpr.Exp) vpr.Exp {
						return e.ex.Get(vBase, vIdx, cptParam(length, t), n, ctx)
					})
				}), true
			}

		case *in.ArrayUpdate:
			if length, t, ok := context.MatchArray(ctx, n.GetTyp()); ok {
				return util.FlatMap(ctx.Expression(n.Base), func(vBase vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.FlatMap(ctx.Expression(n.Left), func(vIdx vpr.Exp) util.CodeWriter[vpr.Exp] {
						return util.Map(ctx.Expression(n.Right), func(vVal vpr.Exp) vpr.Exp {
							return e.ex.Update(vBase, vIdx, vVal, cptParam(length, t), n, ctx)
						})
					})
				}), true
			}

		case *in.DfltVal:
			if length, t, ok := context.MatchArray(ctx, n.GetTyp()); ok {
				if n.GetTyp().GetAddressability() == theory.Exclusive {
					pos, info, errT := arrayMeta(n)
					return util.UnitWriter[util.CodeKind, vpr.Exp](e.exDfltFunc.Apply(nil, cptParam(length, t))(pos, info, errT)(ctx)), true
				}
				return util.UnitWriter[util.CodeKind, vpr.Exp](e.sh.Nil(cptParam(length, t), n, ctx)), true
			}

		case *in.ArrayLit:
			if length, t, ok := context.MatchArray(ctx, n.GetTyp()); ok {
				return util.Map(ctx.Expression(in.NewSequenceLit(length, t, n.Elems, n.GetInfo())), func(vLit vpr.Exp) vpr.Exp {
					return e.ex.FromSeq(vLit, cptParam(length, t), n, ctx)
				}), true
			}

		case *in.Length:
			if length, t, ok := context.MatchArray(ctx, n.Exp.GetTyp()); ok {
				if n.Exp.GetTyp().GetAddressability() == theory.Exclusive {
					return util.Map(ctx.Expression(n.Exp), func(v vpr.Exp) vpr.Exp {
						return e.ex.Length(v, cptParam(length, t), n, ctx)
					}), true
				}
				return util.Map(ctx.Reference(n.Exp.(in.Location)), func(v vpr.Exp) vpr.Exp {
					return e.sh.Length(v, cptParam(length, t), n, ctx)
				}), true
			}
			if t, ok := matchPointerToArray(ctx, n.Exp.GetTyp()); ok {
				expInfo := n.Exp.GetInfo()
				derefExp := in.NewDeref(n.Exp, in.NewPointerT(t, t.Addressability), expInfo)
				return util.MustApply(e.Expression(leafCtx), in.Expr(in.NewLength(derefExp, expInfo))), true
			}

		case *in.Capacity:
			if length, t, ok := context.MatchArray(ctx, n.Exp.GetTyp()); ok {
				if n.Exp.GetTyp().GetAddressability() == theory.Exclusive {
					return util.Map(ctx.Expression(n.Exp), func(v vpr.Exp) vpr.Exp {
						return e.ex.Length(v, cptParam(length, t), n, ctx)
					}), true
				}
				return util.Map(ctx.Reference(n.Exp.(in.Location)), func(v vpr.Exp) vpr.Exp {
					return e.sh.Length(v, cptParam(length, t), n, ctx)
				}), true
			}
			if t, ok := matchPointerToArray(ctx, n.Exp.GetTyp()); ok {
				expInfo := n.Exp.GetInfo()
				derefExp := in.NewDeref(n.Exp, in.NewPointerT(t, t.Addressability), expInfo)
				return util.MustApply(e.Expression(leafCtx), in.Expr(in.NewCapacity(derefExp, expInfo))), true
			}

		case *in.SequenceConversion:
			if length, t, ok := context.MatchArray(ctx, n.Expr.GetTyp()); ok {
				// for a shared array, `ctx.expression` already yields the corresponding exclusive array
				// (which requires read access to all of its elements), whose elements are exclusive as well.
				elemT := t.WithAddressability(theory.ArrayElement(theory.Exclusive))
				return util.Map(ctx.Expression(n.Expr), func(vE vpr.Exp) vpr.Exp {
					return e.ex.ToSeq(vE, cptParam(length, elemT), n, ctx)
				}), true
			}

		case *in.SetConversion:
			if length, t, ok := context.MatchArray(ctx, n.Expr.GetTyp()); ok {
				pos, info, errT := arrayMeta(n)
				return util.Map(ctx.Expression(n.Expr), func(vE vpr.Exp) vpr.Exp {
					return ctx.SeqToSet().Create(e.ex.ToSeq(vE, cptParam(length, t), n, ctx), pos, info, errT)
				}), true
			}

		case *in.MultisetConversion:
			if length, t, ok := context.MatchArray(ctx, n.Expr.GetTyp()); ok {
				pos, info, errT := arrayMeta(n)
				return util.Map(ctx.Expression(n.Expr), func(vE vpr.Exp) vpr.Exp {
					return ctx.SeqToMultiset().Create(e.ex.ToSeq(vE, cptParam(length, t), n, ctx), pos, info, errT)
				}), true
			}

		case *in.Contains:
			if length, t, ok := context.MatchArray(ctx, n.Right.GetTyp()); ok {
				pos, info, errT := arrayMeta(n)
				return util.FlatMap(ctx.Expression(n.Left), func(vX vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(ctx.Expression(n.Right), func(vE vpr.Exp) vpr.Exp {
						return vpr.NewSeqContains(vX, e.ex.ToSeq(vE, cptParam(length, t), n, ctx), pos, info, errT)
					})
				}), true
			}

		case *in.Multiplicity:
			if length, t, ok := context.MatchArray(ctx, n.Right.GetTyp()); ok {
				pos, info, errT := arrayMeta(n)
				return util.FlatMap(ctx.Expression(n.Left), func(vX vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(ctx.Expression(n.Right), func(vE vpr.Exp) vpr.Exp {
						return ctx.SeqMultiplicity().Create(vX, e.ex.ToSeq(vE, cptParam(length, t), n, ctx), pos, info, errT)
					})
				}), true
			}
		}

		// case (loc: in.Location) :: ctx.Array(len, t) / Shared
		if loc, ok := x.(in.Location); ok && loc.GetTyp().GetAddressability() == theory.Shared {
			if length, t, ok := context.MatchArray(ctx, loc.GetTyp()); ok {
				pos, info, errT := arrayMeta(loc)
				return util.FlatMap(ctx.Reference(loc), func(arg vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.CodeFuncAppPreconditionInContext(ctx,
						e.conversionFunc.Apply([]vpr.Exp{arg}, cptParam(length, t))(pos, info, errT)(ctx),
						func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
							return reporting.NewLoadError(info).DueTo(reporting.NewInsufficientPermissionError(info))
						},
					)
				}), true
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.TypeEncoding.Expression(leafCtx))
}

// Reference encodes the reference of an expression.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at shared operations on type T.
// Super implements shared variables with Variable.
//
//	Ref[ (e: [n]T)[idx] ] -> sh_array_get(Ref[e], [idx], n)
//	Ref[ (e: *[n]T)[idx] ] -> sh_array_get(Ref[*e], [idx], n)
func (e *ArrayEncoding) Reference(leafCtx combinators.Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] {
	ctx := arrayContext(leafCtx)
	get := func(base in.Location, loc *in.IndexedExp, length *big.Int, t in.Type) util.CodeWriter[vpr.Exp] {
		return util.FlatMap(ctx.Reference(base), func(vBase vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.Map(ctx.Expression(loc.Index), func(vIdx vpr.Exp) vpr.Exp {
				return e.sh.Get(vBase, vIdx, cptParam(length, t), loc, ctx)
			})
		})
	}
	return rt.OrElse(func(x in.Location) (util.CodeWriter[vpr.Exp], bool) {
		loc, ok := x.(*in.IndexedExp)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		if length, t, ok := context.MatchArray(ctx, loc.Base.GetTyp()); ok && loc.GetTyp().GetAddressability() == theory.Shared {
			return get(loc.Base.(in.Location), loc, length, t), true
		}
		if arrayT, ok := matchPointerToArray(ctx, loc.Base.GetTyp()); ok {
			derefBase := in.NewDeref(loc.Base, loc.BaseUnderlyingType, loc.Base.GetInfo())
			return get(derefBase, loc, arrayT.Length, arrayT.Elems), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.TypeEncoding.Reference(leafCtx))
}

// AddressFootprint encodes the permissions for all addresses of a shared type,
// i.e. all permissions involved in converting the shared location to an exclusive r-value.
// An encoding for type T should be defined at all shared locations of type T.
//
//	Footprint[loc: [n]T] -> forall idx :: {trigger} 0 <= idx < n ==> Footprint[ loc[idx] ]
//	  where trigger = sh_array_get(Ref[loc], idx, n)
//
// We do not use let because (at the moment) Viper does not accept quantified permissions with let expressions.
func (e *ArrayEncoding) AddressFootprint(leafCtx combinators.Context) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] {
	ctx := arrayContext(leafCtx)
	return func(x rt.Tuple2[in.Location, in.Expr]) (util.CodeWriter[vpr.Exp], bool) {
		loc, perm := x.F1, x.F2
		length, t, ok := context.MatchArray(ctx, loc.GetTyp())
		if !ok || loc.GetTyp().GetAddressability() != theory.Shared {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := arrayMeta(loc)
		typ := context.UnderlyingType(ctx, loc.GetTyp())
		trigger := func(idx *vpr.LocalVar) []*vpr.Trigger {
			return []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{e.sh.Get(ctx.Reference(loc).Res, idx, cptParam(length, t), loc, ctx)}, pos, info, errT)}
		}
		body := func(idx *in.BoundVar) util.CodeWriter[vpr.Exp] {
			return ctx.Footprint(in.NewIndexedExp(loc, idx, typ, loc.GetInfo()), perm)
		}
		return util.Map(e.boundedQuant(length, trigger, body, loc, ctx), func(forall *vpr.Forall) vpr.Exp {
			// to eliminate nested quantified permissions, which are not supported by the silver ast.
			return util.BigAnd(vpr.QuantifiedPermissions.DesugarSourceQuantifiedPermissionSyntax(forall), pos, info, errT)
		}), true
	}
}

// IsComparable encodes whether a value is comparable or not.
//
//	isComp[ e: [n]T ] -> forall idx :: { isComp[ e[idx] ] } 0 <= idx < n ==> isComp[ e[idx] ]
func (e *ArrayEncoding) IsComparable(leafCtx combinators.Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	ctx := arrayContext(leafCtx)
	return func(exp in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		length, _, ok := context.MatchArray(ctx, exp.GetTyp())
		if !ok {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		base := util.MustApply(e.TypeEncoding.IsComparable(leafCtx), exp)
		if _, isLeft := base.Left(); isLeft {
			return base, true
		}
		pos, info, errT := arrayMeta(exp)
		// if this is executed, then type parameter must have dynamic comparability
		idx := in.NewBoundVar("idx", indexType(), exp.GetInfo())
		vIdxDecl := ctx.Variable(idx)
		baseTyp := context.UnderlyingType(ctx, exp.GetTyp())
		elem := ctx.IsComparable(in.NewIndexedExp(exp, idx, baseTyp, exp.GetInfo()))
		if _, isLeft := elem.Left(); isLeft {
			gobrautil.Violation("An incomparable array entails an incomparable element type.")
		}
		return util.Right[bool, util.CodeWriter[vpr.Exp]](util.Map(util.CodePure(elem.Right()), func(rhs vpr.Exp) vpr.Exp {
			return vpr.NewForall(
				[]*vpr.LocalVarDecl{vIdxDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{rhs}, pos, info, errT)},
				vpr.NewImplies(boundaryCondition(vIdxDecl.LocalVar(), length, exp), rhs, pos, info, errT),
				pos, info, errT,
			)
		})), true
	}
}

// replaceByResult is Scala `.transform{ case v: vpr.LocalVar if v.name == name => vpr.Result(typ)() }`.
func replaceByResult(exp vpr.Exp, name string, typ vpr.Type) vpr.Exp {
	return rt.As[vpr.Exp](exp.Transform(func(n vpr.Node) (vpr.Node, bool) {
		if v, ok := n.(*vpr.LocalVar); ok && v.Name() == name {
			return vpr.NewResult(typ, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), true
		}
		return nil, false
	}, vpr.Traverse.Innermost()))
}

// decreasesWildcard is Scala synthesized(termination.DecreasesWildcard(None))("This function is assumed to terminate").
func decreasesWildcard() vpr.Exp {
	return util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")
}

// genConversionFunc generates:
//
//	function arrayConversion(x: [([n]T)@]): ([n]T)°
//	  requires acc(Footprint[x], _)
//	  ensures  [x == result]
func (e *ArrayEncoding) genConversionFunc(t *ComponentParameter, ctx context.Context) *vpr.Function {
	argType := t.ArrayT(theory.Shared)
	// variable name does not matter because it is the only argument
	x := in.NewLocalVar("x", argType, reporting.ParserInternalSingleton)
	resultType := argType.WithAddressability(theory.Exclusive)
	vResultType := e.Typ(ctx).Apply(resultType)
	// variable name does not matter because it is turned into a vpr.Result
	resultVar := in.NewLocalVar("res", resultType, reporting.ParserInternalSingleton)
	eq := util.MustApply(e.Equal(ctx), rt.Tuple3[in.Expr, in.Expr, in.Node]{F1: x, F2: resultVar, F3: x})
	// replace resultVar with vpr.Result
	post := replaceByResult(util.CodePure(eq).Res, resultVar.Id, vResultType)
	footprint := util.MustApply(e.AddressFootprint(ctx), rt.Tuple2[in.Location, in.Expr]{F1: x, F2: in.NewWildcardPerm(reporting.ParserInternalSingleton)})

	return vpr.NewFunction(
		names.ArrayConversionFunc+"_"+t.Serialize(),
		[]*vpr.LocalVarDecl{e.Variable(ctx).Apply(in.BodyVar(x))},
		vResultType,
		[]vpr.Exp{util.CodePure(footprint).Res, decreasesWildcard()},
		[]vpr.Exp{post},
		rt.None[vpr.Exp](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genExDfltFunc generates:
//
//	function arrayDefault(): ([n]T)°
//	  ensures len(result) == n
//	  ensures Forall idx :: {result[idx]} 0 <= idx < n ==> [result[idx] == dflt(T)]
//	  decreases _
func (e *ArrayEncoding) genExDfltFunc(t *ComponentParameter, ctx context.Context) *vpr.Function {
	resType := t.ArrayT(theory.Exclusive)
	vResType := e.Typ(ctx).Apply(resType)
	src := in.NewDfltVal(resType, reporting.ParserInternalSingleton)
	srcInfo := src.GetInfo()
	// variable name does not matter because it is turned into a vpr.Result
	resDummy := in.NewLocalVar("res", resType, srcInfo)
	// variable name does not matter because it is the only variable occurring in the current scope
	idx := in.NewBoundVar("idx", indexType(), srcInfo)
	vIdx := ctx.Variable(idx)
	resAccess := in.NewIndexedExp(resDummy, idx, resType, srcInfo)
	lenEq := replaceByResult(util.CodePure(ctx.Equal(in.NewLength(resDummy, srcInfo), intLit(resType.Length, srcInfo), src)).Res, resDummy.Id, vResType)
	idxEq := replaceByResult(util.CodePure(ctx.Equal(resAccess, in.NewDfltVal(resType.Elems, srcInfo), src)).Res, resDummy.Id, vResType)
	trigger := e.ex.Get(vpr.NewResult(vResType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), vIdx.LocalVar(), t, src, ctx)
	arrayEq := vpr.NewForall(
		[]*vpr.LocalVarDecl{vIdx},
		[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{trigger}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)},
		vpr.NewImplies(boundaryCondition(vIdx.LocalVar(), t.Len, src), idxEq, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)

	return vpr.NewFunction(
		names.ArrayDefaultFunc+"_"+t.Serialize(),
		nil,
		vResType,
		[]vpr.Exp{decreasesWildcard()},
		[]vpr.Exp{lenEq, arrayEq},
		rt.None[vpr.Exp](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// freshName is Scala ctx.freshNames.next() on the (infinite) fresh-name iterator.
func freshName(ctx context.Context) string {
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	return name
}

// boundaryCondition returns: 0 <= 'base' && 'base' < 'length'.
func boundaryCondition(base vpr.Exp, length *big.Int, src in.Node) vpr.Exp {
	pos, info, errT := arrayMeta(src)
	return vpr.NewAnd(
		vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), pos, info, errT), base, pos, info, errT),
		vpr.NewLtCmp(base, vpr.NewIntLit(length, pos, info, errT), pos, info, errT),
		pos, info, errT,
	)
}

// boundedQuant returns: Forall idx :: {'trigger'(idx)} 0 <= idx && idx < 'length' => ['body'(idx)].
func (e *ArrayEncoding) boundedQuant(
	length *big.Int,
	trigger arrayTrigger,
	body func(idx *in.BoundVar) util.CodeWriter[vpr.Exp],
	src in.Node,
	ctx context.Context,
) util.CodeWriter[*vpr.Forall] {
	pos, info, errT := arrayMeta(src)
	idx := in.NewBoundVar(freshName(ctx), indexType(), src.GetInfo())
	vIdx := ctx.Variable(idx)
	return util.Map(util.CodePure(body(idx)), func(vBody vpr.Exp) *vpr.Forall {
		return vpr.NewForall(
			[]*vpr.LocalVarDecl{vIdx},
			trigger(vIdx.LocalVar()),
			vpr.NewImplies(boundaryCondition(vIdx.LocalVar(), length, src), vBody, pos, info, errT),
			pos, info, errT,
		)
	})
}

// copyArray copies an array into a fresh variable.
//
// For e: ([n]T)° returns: x = [e]; (x, idx => ex_array_get(x, idx, n)
// For e: ([n]T)@ returns: x = Ref[e]; (x, idx => sh_array_get(x, idx, n)
func (e *ArrayEncoding) copyArray(exp in.Expr, ctx context.Context) util.CodeWriter[copyResult] {
	length, t, isArray := context.MatchArray(ctx, exp.GetTyp())
	loc, isLoc := exp.(in.Location)
	exclusive := exp.GetTyp().GetAddressability() == theory.Exclusive
	if !isArray || !exclusive && !isLoc {
		gobrautil.Violation(fmt.Sprintf("Expected array, but got %v.", exp))
	}
	pos, info, errT := arrayMeta(exp)
	source, get := ctx.Expression, e.ex.Get
	if !exclusive {
		source, get = func(in.Expr) util.CodeWriter[vpr.Exp] { return ctx.Reference(loc) }, e.sh.Get
	}
	return util.FlatMap(source(exp), func(vS vpr.Exp) util.CodeWriter[copyResult] {
		x := in.NewLocalVar(freshName(ctx), exp.GetTyp(), exp.GetInfo())
		vX := e.Variable(ctx).Apply(in.BodyVar(x))
		return util.FlatMap(util.CodeLocal(vX), func(util.Unit) util.CodeWriter[copyResult] {
			return util.Map(util.CodeBind(vX.LocalVar(), vS), func(util.Unit) copyResult {
				return copyResult{x: x, trigger: func(vIdx *vpr.LocalVar) []*vpr.Trigger {
					return []*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{get(vX.LocalVar(), vIdx, cptParam(length, t), exp, ctx)}, pos, info, errT)}
				}}
			})
		})
	})
}
