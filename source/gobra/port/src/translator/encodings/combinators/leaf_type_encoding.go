// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/combinators/LeafTypeEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Translation notes (behaviour preserved):
//   - Scala `trait LeafTypeEncoding extends TypeEncoding` becomes a Go interface (the landed leaf
//     encodings embed `combinators.LeafTypeEncoding` and assert `var _ combinators.LeafTypeEncoding = ...`);
//     the trait bodies live on LeafTypeEncodingImpl.
//   - Scala `default(super.assignment(ctx)) { case ... }` is
//     rt.OrElse(newCases, s.TypeEncodingImpl.Assignment(ctx)), so leaf cases take precedence over the inherited fallback.
//     i.e. the new cases take precedence and the super implementation is the fallback.
//   - Scala patterns `loc :: t / Shared` and `dflt :: t / Shared` become a type switch on the node
//     together with GetTyp().GetAddressability() == theory.Shared; the guards `typ(ctx).isDefinedAt(t)`
//     consult Self.Typ (Scala virtual typ), exactly as in TypeEncodingImpl.
//   - Scala `ctx.expression(loc).map(_.asInstanceOf[vpr.FieldAccess])`: the translated reference of a
//     shared location is a Viper field access; the Go type assertion panics on a different node type,
//     which is Scala's ClassCastException for asInstanceOf.
//   - Scala `ctx.field.field(t.withAddressability(Exclusive))(ctx)` is
//     ctx.Field().Field(t.WithAddressability(theory.Exclusive), ctx).

package combinators

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// LeafTypeEncoding is the simplified type encoding interface for types T with a layout of:
// (1) Layout(T°) = X, (2) Layout(T@) = ref |-> X, for some layout X. Examples are bool, int, *T,
// and ghost types.
type LeafTypeEncoding interface {
	TypeEncoding
}

// LeafTypeEncodingImpl carries the trait bodies of LeafTypeEncoding.
type LeafTypeEncodingImpl struct {
	TypeEncodingImpl
}

// Assignment encodes an assignment. The first and second argument is the left-hand side and
// right-hand side, respectively.
//
// To avoid conflicts with other encodings, an encoding for type T should be defined at the
// following left-hand sides: (1) exclusive variables of type T, (2) exclusive operations on type T
// (e.g. a field access for structs), (3) shared expressions of type T. In particular, being defined
// at shared operations on type T causes conflicts with (3).
//
// Super implements:
// [v: T° = rhs] -> VAR[v] = [rhs]
// [loc: T@ = rhs] -> exhale Footprint[loc]; inhale Footprint[loc] && [loc == rhs]
//
// [loc: T@ = rhs] -> [loc] = [rhs]
func (s *LeafTypeEncodingImpl) Assignment(ctx Context) rt.PF[rt.Tuple3[in.Assignee, in.Expr, in.Node], util.CodeWriter[vpr.Stmt]] {
	return rt.OrElse(func(x rt.Tuple3[in.Assignee, in.Expr, in.Node]) (util.CodeWriter[vpr.Stmt], bool) {
		// case (in.Assignee((loc: in.Location) :: t / Shared), rhs, src) if typ(ctx).isDefinedAt(t) =>
		loc, isLoc := in.AssigneeOp(x.F1).(in.Location)
		if !isLoc {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		t := loc.GetTyp()
		if t.GetAddressability() != theory.Shared {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		if !s.self().Typ(ctx).IsDefinedAt(t) {
			return util.CodeWriter[vpr.Stmt]{}, false
		}
		pos, info, errT := metaOf(x.F3)
		// for { rhs <- ctx.expression(rhs); lval <- ctx.expression(loc).map(_.asInstanceOf[vpr.FieldAccess]) }
		// yield vpr.FieldAssign(lval, rhs)
		return util.FlatMap(ctx.Expression(x.F2), func(rhs vpr.Exp) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(ctx.Expression(loc), func(l vpr.Exp) util.CodeWriter[vpr.Stmt] {
				lval := l.(*vpr.FieldAccess)
				return util.UnitWriter[util.CodeKind](vpr.Stmt(vpr.NewFieldAssign(lval, rhs, pos, info, errT)))
			})
		}), true
	}, s.TypeEncodingImpl.Assignment(ctx))
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values. Super implements
// exclusive variables and constants with Variable and globalVar, respectively.
//
// R[ dflt(T@) ] -> null
// R[ loc: T@ ] -> Ref[loc].val
func (s *LeafTypeEncodingImpl) Expression(ctx Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.DfltVal:
			// case (dflt: in.DfltVal) :: t / Shared if typ(ctx).isDefinedAt(t) => unit(withSrc(vpr.NullLit(), dflt))
			t := n.GetTyp()
			if t.GetAddressability() != theory.Shared {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			if !s.self().Typ(ctx).IsDefinedAt(t) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			return util.UnitWriter[util.CodeKind](vpr.Exp(WithSrc(vpr.NewNullLit, n))), true
		case in.Location:
			// case (loc: in.Location) :: t / Shared if typ(ctx).isDefinedAt(t) =>
			//   for { vLoc <- ctx.reference(loc) } yield vpr.FieldAccess(vLoc, ctx.field.field(t.withAddressability(Exclusive))(ctx))
			t := n.GetTyp()
			if t.GetAddressability() != theory.Shared {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			if !s.self().Typ(ctx).IsDefinedAt(t) {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			pos, info, errT := metaOf(n)
			return util.Map(ctx.Reference(n), func(vLoc vpr.Exp) vpr.Exp {
				return vpr.NewFieldAccess(vLoc, ctx.Field().Field(t.WithAddressability(theory.Exclusive), ctx), pos, info, errT)
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, s.TypeEncodingImpl.Expression(ctx))
}

// AddressFootprint encodes the permissions for all addresses of a shared type, i.e. all
// permissions involved in converting the shared location to an exclusive r-value. An encoding for
// type T should be defined at all shared locations of type T.
//
// Footprint[loc: T@, perm] -> acc([loc], [perm])
func (s *LeafTypeEncodingImpl) AddressFootprint(ctx Context) rt.PF[rt.Tuple2[in.Location, in.Expr], util.CodeWriter[vpr.Exp]] {
	return func(x rt.Tuple2[in.Location, in.Expr]) (util.CodeWriter[vpr.Exp], bool) {
		// case (loc :: t / Shared, p) if typ(ctx).isDefinedAt(t) =>
		loc, p := x.F1, x.F2
		t := loc.GetTyp()
		if t.GetAddressability() != theory.Shared {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		if !s.self().Typ(ctx).IsDefinedAt(t) {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		pos, info, errT := metaOf(loc)
        if owner,ok:=ctx.(interface{ScopedSourceWriterCausedBy()bool});ok&&owner.ScopedSourceWriterCausedBy(){
            // LeafTypeEncoding.scala83–88: source inner map for the cast,
            // then the separate yield map creates the actual Some.
            return util.FlatMap(ctx.Expression(p),func(vprPerm vpr.Exp)util.CodeWriter[vpr.Exp]{
                locW:=util.Map(ctx.Expression(loc),func(e vpr.Exp)*vpr.FieldAccess{return rt.As[*vpr.FieldAccess](e)})
                return util.Map(locW,func(l *vpr.FieldAccess)vpr.Exp{
                    result,known:=vpr.ScopedSourceNewFieldAccessPredicateSome(l,vprPerm,pos,info,errT)
                    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source leaf permission Option"})}
                    return result
                })
            }),true
        }
		// for { vprPerm <- ctx.expression(p); l <- ctx.expression(loc).map(_.asInstanceOf[vpr.FieldAccess]) }
		// yield vpr.FieldAccessPredicate(l, Some(vprPerm))
		return util.FlatMap(ctx.Expression(p), func(vprPerm vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(ctx.Expression(loc), func(e vpr.Exp) util.CodeWriter[vpr.Exp] {
				l := e.(*vpr.FieldAccess)
				return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewFieldAccessPredicate(l, rt.Some(vprPerm), pos, info, errT)))
			})
		}), true
	}
}
