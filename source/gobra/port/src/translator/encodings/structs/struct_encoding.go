// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/structs/StructEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewStructEncoding passes this
//     encoding as Self so that they see StructEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns, the
//     struct components and the translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Struct(fs) / m` is context.MatchStruct(ctx, e.GetTyp()) together with
//     e.GetTyp().GetAddressability().
//   - A Scala case that does not match falls through to the later cases. The case for shared locations
//     therefore follows the type switch in Expression: a shared field of struct type must reach it.
package structs

import (
	"fmt"
	"slices"
	"strings"

	in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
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

// ComponentParameter is the parameter of struct components
// (Scala type ComponentParameter = Vector[(vpr.Type, Boolean)]).
type ComponentParameter = []FieldTypeGhost

// FieldTypeGhost is the Scala tuple (vpr.Type, Boolean): a field's Viper type and ghostness.
type FieldTypeGhost struct {
	Type  vpr.Type
	Ghost bool
}

// cptParam computes the component parameter: fields.map(f => (ctx.typ(f.typ), f.ghost)).
func cptParam(fields []*in.Field, ctx context.Context) ComponentParameter {
	res := make(ComponentParameter, len(fields))
	for i, f := range fields {
		res[i] = FieldTypeGhost{Type: ctx.Typ(f.Typ), Ghost: f.Ghost}
	}
	return res
}

// tupleExclusiveStructComponent is the anonymous `new ExclusiveStructComponent{ ... }` bound to
// `private val ex`. For now, we use a simple tuple domain.
type tupleExclusiveStructComponent struct {
	exclusiveStructComponent
}

var _ ExclusiveStructComponent = tupleExclusiveStructComponent{}

// Finalize is the inherited, empty Generator.finalize.
func (tupleExclusiveStructComponent) Finalize(func(vpr.Member)) {}

// Typ is ctx.tuple.typ(vti.map(_._1)).
func (tupleExclusiveStructComponent) Typ(vti ComponentParameter, ctx context.Context) vpr.Type {
	tuple := ctx.Tuple()
	types := make([]vpr.Type, len(vti))
	for i, f := range vti {
		types[i] = f.Type
	}
	return tuple.Typ(types)
}

// Get is withSrc(ctx.tuple.get(base, idx, vti.size), src).
func (tupleExclusiveStructComponent) Get(base vpr.Exp, idx int, vti ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	tuple := ctx.Tuple()
	arity := len(vti)
	pos, info, errT := structMeta(src)
	return tuple.Get(base, idx, arity, pos, info, errT)
}

// Create is withSrc(ctx.tuple.create(args), src).
func (tupleExclusiveStructComponent) Create(args []vpr.Exp, _ ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	tuple := ctx.Tuple()
	pos, info, errT := structMeta(src)
	return tuple.Create(args, pos, info, errT)
}

// Update is the trait's default implementation, which calls Get and Create of this component.
func (c tupleExclusiveStructComponent) Update(base vpr.Exp, idx int, newVal vpr.Exp, vti ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	return c.exclusiveStructComponent.Update(c, base, idx, newVal, vti, src, ctx)
}

// structFields is the Vector[in.Field] argument of shDfltFunc. The generator compares its arguments
// with rt.Equal; Equals and HashCode provide Scala's equality on vectors of fields.
type structFields struct{ fields in.SourceStructFieldsVector }

func (k structFields) Equals(other any) bool {
	o, ok := other.(structFields)
	if !ok || k.fields.Len() != o.fields.Len() {
		return false
	}
	otherFields:=o.fields.Values()
	for i, f := range k.fields.Values() {
		if !equalFields(f, otherFields[i]) {
			return false
		}
	}
	return true
}

// HashCode is consistent with Equals: equal fields have equal serializations.
func (k structFields) HashCode() int32 { return rt.Hash(names.SerializeFields(k.fields.Values())) }

// equalFields is the case-class equality of in.Field(name, typ, ghost).
func equalFields(l, r *in.Field) bool {
	return l.Name == r.Name && l.Ghost == r.Ghost && in.EqualTypes(l.Typ, r.Typ)
}

// StructEncoding is the Scala class StructEncoding extends TypeEncoding.
type StructEncoding struct {
	combinators.TypeEncoding

	ex ExclusiveStructComponent
	sh SharedStructComponent

	shDfltFunc context.FunctionGenerator[structFields]
}

var _ combinators.TypeEncoding = (*StructEncoding)(nil)

// NewStructEncoding mirrors `new StructEncoding`.
func NewStructEncoding() *StructEncoding{return newStructEncoding(false)}

// Selected shared-default generator cache. The separate SharedStructComponent
// cache owner remains the same existing component in both constructors.
func NewScopedSourceStructEncoding()*StructEncoding{return newStructEncoding(true)}

func newStructEncoding(sourceMode bool)*StructEncoding{
	e := &StructEncoding{
		ex: tupleExclusiveStructComponent{},
		sh: NewSharedStructComponentImpl(),
	}
	e.TypeEncoding = &combinators.TypeEncodingImpl{Self: e}
    if sourceMode{
        // The source key is the retained Vector[in.Field], not a fresh
        // structFields product or its read-only native slice projection.
        keys,known:=scalachamp.NewOps(
            func(k structFields)(uint32,bool){return in.SourceStructFieldsVectorHash(k.fields)},
            func(a,b structFields)(bool,bool){return in.SourceStructFieldsVectorEqual(a.fields,b.fields)},
            func(a,b structFields)(bool,bool){return in.SourceStructFieldsVectorSame(a.fields,b.fields)},
        )
        if !known{panic("source struct default Vector key operations unavailable")}
        e.shDfltFunc=context.NewScopedSourceFunctionGenerator(keys,e.genShDfltFunc)
    }else{
        e.shDfltFunc = context.NewFunctionGenerator[structFields](e.genShDfltFunc)
    }
	return e
}

// structContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func structContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("struct encoding applied to an incomplete translator context")
	}
	return ctx
}

// structMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func structMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// structSequence is Scala `sequence(xs map f)`.
func structSequence[T any](xs []T, f func(T) util.CodeWriter[vpr.Exp]) util.CodeWriter[[]vpr.Exp] {
	ws := make([]util.CodeWriter[vpr.Exp], len(xs))
	for i, x := range xs {
		ws[i] = f(x)
	}
	return util.SequenceWriters(ws)
}

// structSeqns is Scala `seqns(ws)`, as a statement.
func structSeqns(ws []util.CodeWriter[vpr.Stmt]) util.CodeWriter[vpr.Stmt] {
	return util.Map(util.CodeSeqns(ws), func(s *vpr.Seqn) vpr.Stmt { return s })
}

// Finalize mirrors override def finalize(addMemberFn).
func (e *StructEncoding) Finalize(addMemberFn func(vpr.Member)) {
	e.ex.Finalize(addMemberFn)
	e.sh.Finalize(addMemberFn)
	e.shDfltFunc.Finalize(addMemberFn)
}

// Typ translates a type into a Viper type.
func (e *StructEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := structContext(leafCtx)
	isDefinedAt := func(x in.Type) bool {
		x, _ = context.MatchAddressability(x)
		_, ok := context.MatchStruct(ctx, x)
		return ok
	}
	apply := func(x in.Type) vpr.Type {
		x, m := context.MatchAddressability(x)
		fs, ok := context.MatchStruct(ctx, x)
		if !ok {
			panic(rt.NewMatchError(x))
		}
		vti := cptParam(fs, ctx)
		if m == theory.Exclusive {
			return e.ex.Typ(vti, ctx)
		}
		return e.sh.Typ(vti, ctx)
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

// Initialization returns initialization code for a declared location with the scope of a body.
// The initialization code has to guarantee that:
// (1) the declared variable has its default value afterwards
// (2) all permissions for the declared variables are owned afterwards
//
// Super implements:
//
//	Initialize[loc: T°] -> assume [loc == dflt(T)]
//	Initialize[loc: T@] -> inhale Footprint[loc]; assume [loc == dflt(T)]
//
// Initialize[l: Struct{F}] -> FOREACH f in F: Initialize[l.f]
func (e *StructEncoding) Initialization(leafCtx combinators.Context) rt.PF[in.Location, util.CodeWriter[vpr.Stmt]] {
	ctx := structContext(leafCtx)
	return func(l in.Location) (util.CodeWriter[vpr.Stmt], bool) {
		fs, ok := context.MatchStruct(ctx, l.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		return util.FlatMap(util.CodeBindExpr(l, ctx), func(x *in.LocalVar) util.CodeWriter[vpr.Stmt] {
			fas := fieldAccesses(x, fs)
			ws := make([]util.CodeWriter[vpr.Stmt], len(fas))
			for i, fa := range fas {
				ws[i] = ctx.Initialization(fa)
			}
			return structSeqns(ws)
		}), true
	}
}

// Assignment encodes an assignment. The first and second argument are the left-hand side and
// right-hand side, respectively.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at the
// following left-hand sides:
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
// [e.f: Struct{F}° = rhs] -> [ e = e[f := rhs] ]
// [lhs: Struct{F}@ = rhs] -> FOREACH f in F: [lhs.f = rhs.f]
func (e *StructEncoding) Assignment(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	ctx := structContext(leafCtx)
	return rt.OrElse(func(args rt.Tuple3[in.Assignee, in.Expr, in.Node]) (util.CodeWriter[vpr.Stmt], bool) {
		lhs, rhs, src := in.AssigneeOp(args.F1), args.F2, args.F3

		// case (in.Assignee((fa: in.FieldRef) :: _ / Exclusive), rhs, src): the field has any type
		if fa, ok := lhs.(*in.FieldRef); ok && fa.GetTyp().GetAddressability() == theory.Exclusive {
			return ctx.Assignment(in.AssigneeOf(fa.Recv), in.NewStructUpdate(fa.Recv, fa.Field, rhs, src.GetInfo()), src), true
		}

		// case (in.Assignee(lhs :: ctx.Struct(lhsFs) / Shared), rhs :: ctx.Struct(rhsFs), src)
		if lhs.GetTyp().GetAddressability() != theory.Shared {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		lhsFs, ok := context.MatchStruct(ctx, lhs.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		rhsFs, ok := context.MatchStruct(ctx, rhs.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		return util.FlatMap(util.CodeBindExpr(lhs, ctx), func(x *in.LocalVar) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(util.CodeBindExpr(rhs, ctx), func(y *in.LocalVar) util.CodeWriter[vpr.Stmt] {
				lhsFAs, rhsFAs := fieldAccesses(x, lhsFs), fieldAccesses(y, rhsFs)
				ws := make([]util.CodeWriter[vpr.Stmt], min(len(lhsFAs), len(rhsFAs)))
				for i := range ws {
					ws[i] = ctx.Assignment(in.NewAssigneeField(lhsFAs[i]), rhsFAs[i], src)
				}
				return structSeqns(ws)
			})
		}), true
	}, e.TypeEncoding.Assignment(leafCtx))
}

// Equal encodes the comparison of two expressions. The first and second argument are the
// left-hand side and right-hand side, respectively.
// An encoding for type T should be defined at left-hand sides of type T and exclusive *T.
// (Except the encoding of pointer types, which is not defined at exclusive *T to avoid a conflict).
//
// The default implements:
//
//	[lhs: T == rhs: T] -> [lhs] == [rhs]
//	[lhs: *T° == rhs: *T] -> [lhs] == [rhs]
//
// [(lhs: Struct{F}) == rhs: Struct{_}] -> AND f in F: [lhs.f == rhs.f]
// (NOTE: f ranges over actual & ghost fields since `equal` corresponds to ghost comparison)
func (e *StructEncoding) Equal(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return rt.OrElse(e.structEqual(structContext(leafCtx), false), e.TypeEncoding.Equal(leafCtx))
}

// Low encodes `low(e)` by components, as Equal.
//
// [low(e: Struct{F})] -> AND f in F: [low(e.f)] (NOTE: f ranges over actual & ghost fields)
func (e *StructEncoding) Low(leafCtx combinators.Context) rt.PF[rt.Tuple2[in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	ctx := structContext(leafCtx)
	return rt.OrElse(func(x rt.Tuple2[in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		exp, src := x.F1, x.F2
		fs, ok := context.MatchStruct(ctx, exp.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := structMeta(src)
		lowFields := structSequence(fieldAccesses(exp, fs), func(fa *in.FieldRef) util.CodeWriter[vpr.Exp] { return ctx.Low(fa, src) })
		return util.Map(lowFields, func(fields []vpr.Exp) vpr.Exp { return util.BigAnd(fields, pos, info, errT) }), true
	}, e.TypeEncoding.Low(leafCtx))
}

// GoEqual encodes equal operation with go semantics.
//
// [(lhs: Struct{F}) == rhs: Struct{_}] -> AND f in actual(F): [lhs.f == rhs.f]
// (NOTE: f ranges only over actual fields since `goEqual` corresponds to actual comparison)
func (e *StructEncoding) GoEqual(leafCtx combinators.Context) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	ctx := structContext(leafCtx)
	hasGhostStructType := func(x in.Expr) bool {
		t, ok := context.UnderlyingType(ctx, x.GetTyp()).(*in.StructT)
		return ok && t.Ghost
	}
	return rt.OrElse(func(x rt.Tuple3[in.Expr, in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		if _, ok := context.MatchStruct(ctx, x.F1.GetTyp()); !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		if _, ok := context.MatchStruct(ctx, x.F2.GetTyp()); !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		// if lhs is a ghost struct (_not_ an actual struct contains just ghost fields) then we use ghost equality
		isGhostStructComparison := hasGhostStructType(x.F1)
		rt.Require(isGhostStructComparison == hasGhostStructType(x.F2), func() string {
			return "operands of equality operation do not agree on their ghostness"
		})
		return e.structEqual(ctx, !isGhostStructComparison)(x)
	}, e.TypeEncoding.GoEqual(leafCtx))
}

// structEqual encodes equality of two struct values under consideration of either the Go or the
// Gobra/ghost semantics.
//
// useGoEquality:
//
//	[(lhs: Struct{F}) == rhs: Struct{_}] -> AND f in actual(F): [lhs.f == rhs.f] (NOTE: f ranges only over actual fields)
//
// !useGoEquality:
//
//	[(lhs: Struct{F}) == rhs: Struct{_}] -> AND f in F: [lhs.f == rhs.f] (NOTE: f ranges over actual & ghost fields)
func (e *StructEncoding) structEqual(ctx context.Context, useGoEquality bool) rt.PF[rt.Tuple3[in.Expr, in.Expr, in.Node], util.CodeWriter[vpr.Exp]] {
	return func(args rt.Tuple3[in.Expr, in.Expr, in.Node]) (util.CodeWriter[vpr.Exp], bool) {
		lhs, rhs, src := args.F1, args.F2, args.F3
		lhsFs, ok := context.MatchStruct(ctx, lhs.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		rhsFs, ok := context.MatchStruct(ctx, rhs.GetTyp())
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := structMeta(src)
		equalFn := ctx.Equal
		if useGoEquality {
			// keep all fields if we are NOT using Go's equality. Otherwise, only keep actual fields:
			lhsFs, rhsFs = actualFields(lhsFs), actualFields(rhsFs)
			equalFn = ctx.GoEqual
		}
		return util.CodePure(util.FlatMap(util.CodeBindExpr(lhs, ctx), func(x *in.LocalVar) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(util.CodeBindExpr(rhs, ctx), func(y *in.LocalVar) util.CodeWriter[vpr.Exp] {
				lhsFAccs, rhsFAccs := fieldAccesses(x, lhsFs), fieldAccesses(y, rhsFs)
				ws := make([]util.CodeWriter[vpr.Exp], min(len(lhsFAccs), len(rhsFAccs)))
				for i := range ws {
					ws[i] = equalFn(lhsFAccs[i], rhsFAccs[i], src)
				}
				return util.Map(util.SequenceWriters(ws), func(eqs []vpr.Exp) vpr.Exp {
					return util.BigAnd(eqs, pos, info, errT)
				})
			})
		})), true
	}
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
// (2) shared expression of type T
// Super implements exclusive variables and constants with Variable and GlobalVar, respectively.
//
// R[ (e: Struct{F}°).f ] -> ex_struct_get([e], f, F)
// R[ (base: Struct{F})[f = e] ] -> ex_struct_upd([base], f, [e], F)
// R[ dflt(Struct{F}) ] -> create_ex_struct( [T] | (f: T) in F )
// R[ structLit(E) ] -> create_ex_struct( [e] | e in E )
// R[ loc: Struct{F}@ ] -> convert_to_exclusive( Ref[loc] )
func (e *StructEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := structContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.FieldRef); ok {
				recv, recvT := context.MatchTyped(n.Recv)
				if fs, ok := context.MatchStruct(ctx, recvT); ok {
					_, mode := context.MatchAddressability(typ)
					if mode == theory.Exclusive {
						fs := slices.Clone(fs)
						field := n.Field
						return util.Map(ctx.Expression(recv), func(vBase vpr.Exp) vpr.Exp {
							return e.ex.Get(vBase, indexOfField(fs, field), cptParam(fs, ctx), n, ctx)
						}), true
					}
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.StructUpdate); ok {
				if fs, ok := context.MatchStruct(ctx, typ); ok {
					fs := slices.Clone(fs)
					return util.FlatMap(ctx.Expression(n.Base), func(vBase vpr.Exp) util.CodeWriter[vpr.Exp] {
						idx := indexOfField(fs, n.Field)
						return util.Map(ctx.Expression(n.NewVal), func(vVal vpr.Exp) vpr.Exp {
							return e.ex.Update(vBase, idx, vVal, cptParam(fs, ctx), n, ctx)
						})
					}), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if fs, ok := context.MatchStruct(ctx, typ); ok && mode == theory.Exclusive {
					fs := slices.Clone(fs)
					fieldDefaults := make([]in.Expr, len(fs))
					for i, f := range fs {
						fieldDefaults[i] = in.NewDfltVal(f.Typ, n.GetInfo())
					}
					return util.Map(structSequence(fieldDefaults, ctx.Expression), func(args []vpr.Exp) vpr.Exp {
						return e.ex.Create(args, cptParam(fs, ctx), n, ctx)
					}), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if fs, ok := context.MatchRetainedStructFields(ctx, typ); ok && mode == theory.Shared {
					pos, info, errT := structMeta(n)
					return util.UnitWriter[util.CodeKind, vpr.Exp](e.shDfltFunc.Apply(nil, structFields{fs})(pos, info, errT)(ctx)), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.StructLit); ok {
				if fs, ok := context.MatchStruct(ctx, typ); ok {
					fs := slices.Clone(fs)
					return util.Map(structSequence(slices.Clone(n.Args), ctx.Expression), func(args []vpr.Exp) vpr.Exp {
						return e.ex.Create(args, cptParam(fs, ctx), n, ctx)
					}), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if loc, ok := exp.(in.Location); ok {
				typ, mode := context.MatchAddressability(typ)
				if _, ok := context.MatchStruct(ctx, typ); ok && mode == theory.Shared {
					return e.sh.ConvertToExclusive(loc, ctx, e.ex), true
				}
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.TypeEncoding.Expression(leafCtx))
}

// Reference encodes the reference of an expression.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at shared
// operations on type T. Super implements shared variables with Variable.
//
// Ref[ (e: Struct{F}@).f ] -> sh_struct_get(Ref[e], f, F)
func (e *StructEncoding) Reference(leafCtx combinators.Context) rt.PF[in.Location, util.CodeWriter[vpr.Exp]] {
	ctx := structContext(leafCtx)
	return rt.OrElse(func(x in.Location) (util.CodeWriter[vpr.Exp], bool) {
		// The field, not the receiver, has to be shared.
		exp, typ := context.MatchTyped(x)
		if loc, ok := exp.(*in.FieldRef); ok {
			recv, recvT := context.MatchTyped(loc.Recv)
			if fs, ok := context.MatchStruct(ctx, recvT); ok {
				_, mode := context.MatchAddressability(typ)
				if mode == theory.Shared {
					fs := slices.Clone(fs)
					field := loc.Field
					return util.Map(ctx.Reference(rt.As[in.Location](recv)), func(vBase vpr.Exp) vpr.Exp {
						return e.sh.Get(vBase, indexOfField(fs, field), cptParam(fs, ctx), loc, ctx)
					}), true
				}
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.TypeEncoding.Reference(leafCtx))
}

// AddressFootprint encodes the permissions for all addresses of a shared type,
// i.e. all permissions involved in converting the shared location to an exclusive r-value.
// An encoding for type T should be defined at all shared locations of type T.
func (e *StructEncoding) AddressFootprint(leafCtx combinators.Context) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] {
	ctx := structContext(leafCtx)
	return func(x rt.Tuple2[in.Location, in.Expr]) (util.CodeWriter[vpr.Exp], bool) {
		loc, perm := x.F1, x.F2
		if _, ok := context.MatchStruct(ctx, loc.GetTyp()); !ok || loc.GetTyp().GetAddressability() != theory.Shared {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		return e.sh.AddressFootprint(loc, perm, ctx), true
	}
}

// IsComparable encodes whether a value is comparable or not.
//
// isComp[ e: Struct{F} ] -> AND f in F: isComp[e.f]
func (e *StructEncoding) IsComparable(leafCtx combinators.Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	ctx := structContext(leafCtx)
	return func(exp in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		fs, ok := context.MatchStruct(ctx, exp.GetTyp())
		if !ok {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		base := util.MustApply(e.TypeEncoding.IsComparable(leafCtx), exp)
		if _, isLeft := base.Left(); isLeft {
			return base, true
		}
		// if executed, then for all fields f, isComb[exp.f] != Left(false)
		pos, info, errT := structMeta(exp)
		return util.Right[bool, util.CodeWriter[vpr.Exp]](util.CodePure(util.FlatMap(util.CodeBindExpr(exp, ctx), func(x *in.LocalVar) util.CodeWriter[vpr.Exp] {
			// fields that are not ghost and with dynamic comparability; Left(true) can be removed.
			var fsComp []util.CodeWriter[vpr.Exp]
			for _, fa := range fieldAccesses(x, actualFields(fs)) {
				if comp, isRight := util.RightOf(ctx.IsComparable(fa)); isRight {
					fsComp = append(fsComp, comp)
				}
			}
			return util.Map(util.SequenceWriters(fsComp), func(args []vpr.Exp) vpr.Exp {
				return util.BigAnd(args, pos, info, errT)
			})
		}))), true
	}
}

// fieldAccesses returns 'base'.f for every f in 'fields'.
func fieldAccesses(base in.Expr, fields []*in.Field) []*in.FieldRef {
	res := make([]*in.FieldRef, len(fields))
	for i, f := range fields {
		res[i] = in.NewFieldRef(base, f, base.GetInfo())
	}
	return res
}

// actualFields is Scala `fields.filter(f => !f.ghost)`.
func actualFields(fields []*in.Field) []*in.Field {
	res := make([]*in.Field, 0, len(fields))
	for _, f := range fields {
		if !f.Ghost {
			res = append(res, f)
		}
	}
	return res
}

func indexOfField(fs []*in.Field, f *in.Field) int {
	idx := -1
	for i, candidate := range fs {
		if equalFields(candidate, f) {
			idx = i
			break
		}
	}
	gobrautil.ViolationCondition(idx >= 0, func() string {
		show := func(g *in.Field) string { return fmt.Sprintf("Field(%s,%v,%t)", g.Name, g.Typ, g.Ghost) }
		vector := func(part func(*in.Field) string) string {
			parts := make([]string, len(fs))
			for i, g := range fs {
				parts[i] = part(g)
			}
			return "Vector(" + strings.Join(parts, ", ") + ")"
		}
		return fmt.Sprintf("%d, %v, %s, %t, %s - Did not find field %s in %s",
			idx,
			f.Typ.GetAddressability(), vector(func(g *in.Field) string { return g.Typ.GetAddressability().String() }),
			f.Ghost, vector(func(g *in.Field) string { return fmt.Sprint(g.Ghost) }),
			show(f), vector(show),
		)
	})
	return idx
}

// genShDfltFunc generates:
//
//	function shStructDefault(): [Struct{F}@]
//	  ensures AND (f: T) in F. [&result.f == dflt(T)]
//	  decreases _
func (e *StructEncoding) genShDfltFunc(key structFields, ctx context.Context) *vpr.Function {
	fs := key.fields.Values()
	resType := in.NewStructT(key.fields, false, theory.Shared) // ghostness does not matter as the resulting Viper type is the same
	vResType := e.Typ(ctx).Apply(resType)
	src := in.NewDfltVal(resType, reporting.ParserInternalSingleton)
	// variable name does not matter because it is turned into a vpr.Result
	resDummy := in.NewLocalVar("res", resType, src.GetInfo())
	fieldEq := structSequence(fs, func(f *in.Field) util.CodeWriter[vpr.Exp] {
		ref := in.RefOf(in.NewFieldRef(resDummy, f, src.GetInfo()), src.GetInfo())
		// the default value has the type of the reference, i.e. it is the nil pointer to the field's type
		return ctx.Equal(ref, in.NewDfltVal(ref.GetTyp(), src.GetInfo()), src)
	})
	// termination measure
	pre := util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
		return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	}, "This function is assumed to terminate")
	eq := util.CodePure(util.Map(fieldEq, func(eqs []vpr.Exp) vpr.Exp { return util.BigAnd(eqs, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) })).Res
	// replace resDummy with vpr.Result
	post := rt.As[vpr.Exp](eq.Transform(func(n vpr.Node) (vpr.Node, bool) {
		if v, ok := n.(*vpr.LocalVar); ok && v.Name() == resDummy.Id {
			return vpr.NewResult(vResType, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), true
		}
		return nil, false
	}, vpr.Traverse.Innermost()))

	return vpr.NewFunction(
		names.SharedStructDfltFunc+"_"+names.SerializeFields(fs),
		nil,
		vResType,
		[]vpr.Exp{pre},
		[]vpr.Exp{post},
		rt.None[vpr.Exp](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}
