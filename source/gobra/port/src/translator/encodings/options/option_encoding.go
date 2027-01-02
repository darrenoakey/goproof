// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/options/OptionEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewOptionEncoding passes this
//     encoding as Self so that they see OptionEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Option(t) / m` is context.MatchOption(ctx, e.GetTyp()) together with
//     e.GetTyp().GetAddressability(); t is the element type of the option.
package options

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

// OptionEncoding is the leaf type encoding for Gobra's option type.
type OptionEncoding struct {
	combinators.LeafTypeEncoding
}

var _ combinators.LeafTypeEncoding = (*OptionEncoding)(nil)

// NewOptionEncoding mirrors `new OptionEncoding`.
func NewOptionEncoding() *OptionEncoding {
	e := &OptionEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// optionContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func optionContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("option encoding applied to an incomplete translator context")
	}
	return ctx
}

// optionMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func optionMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// Typ translates a type into a Viper type: the option domain type when exclusive, Ref when shared.
func (e *OptionEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
    return &optionTypPartialFunction{ctx:optionContext(leafCtx)}
}

// OptionEncoding.scala26–31: match the outer / before the nested extractor.
// Guard-only lookup and the case-literal body retain the same successful
// element and addressability from their one match; shared has no Typ effect.
type optionTypPartialFunction struct { ctx context.Context }
func (p *optionTypPartialFunction) match(x in.Type) (in.Type,theory.Addressability,bool) {
    t,m:=context.MatchAddressability(x)
    elem,ok:=context.MatchOption(p.ctx,t)
    return elem,m,ok
}
func (p *optionTypPartialFunction) IsDefinedAt(x in.Type) bool {
    _,_,ok:=p.match(x)
    return ok
}
func (p *optionTypPartialFunction) ApplyOrElse(x in.Type,fallback func(in.Type)vpr.Type) vpr.Type {
    elem,m,ok:=p.match(x)
    if !ok {return fallback(x)}
    if m==theory.Exclusive {return p.ctx.Option().Typ(p.ctx.Typ(elem))}
    return vpr.Ref
}
func (p *optionTypPartialFunction) Apply(x in.Type) vpr.Type {
    return p.ApplyOrElse(x,func(y in.Type)vpr.Type{panic(rt.NewMatchError(y))})
}
func (p *optionTypPartialFunction) Lift() func(in.Type)(vpr.Type,bool) {
    return func(x in.Type)(vpr.Type,bool) {
        defined:=true
        result:=p.ApplyOrElse(x,func(in.Type)vpr.Type{defined=false;return nil})
        return result,defined
    }
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
//	R[ dflt(option[T]) ] -> none()
//	R[ none() : option[T] ] -> optNone()
//	R[ some(e) : option[T] ] -> optSome([e])
//	R[ get(e : option[T]) ] -> optGet([e])
//	R[ seq(e : option[T]) ] -> opt2seq([e])
func (e *OptionEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := optionContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		switch n := x.(type) {
		case *in.DfltVal:
			if t, ok := context.MatchOption(ctx, n.GetTyp()); ok && n.GetTyp().GetAddressability() == theory.Exclusive {
				option := ctx.Option()
				typT := ctx.Typ(t)
				pos, info, errT := optionMeta(n)
				return util.UnitWriter[util.CodeKind](vpr.Exp(option.None(typT, pos, info, errT))), true
			}

		case *in.OptionNone:
			typT := ctx.Typ(n.Elem)
			option := ctx.Option()
			pos, info, errT := optionMeta(n)
			return util.UnitWriter[util.CodeKind](vpr.Exp(option.None(typT, pos, info, errT))), true

		case *in.OptionSome:
			return util.Map(ctx.Expression(n.Exp), func(opT vpr.Exp) vpr.Exp {
				option := ctx.Option()
				pos, info, errT := optionMeta(n)
				return option.Some(opT, pos, info, errT)
			}), true

		case *in.OptionGet:
			if t, ok := context.MatchOption(ctx, n.Exp.GetTyp()); ok {
				return util.Map(ctx.Expression(n.Exp), func(opT vpr.Exp) vpr.Exp {
					typT := ctx.Typ(t)
					option := ctx.Option()
					pos, info, errT := optionMeta(n)
					return option.Get(opT, typT, pos, info, errT)
				}), true
			}

		case *in.SequenceConversion:
			if t, ok := context.MatchOption(ctx, n.Expr.GetTyp()); ok {
				return util.Map(ctx.Expression(n.Expr), func(opT vpr.Exp) vpr.Exp {
					typT := ctx.Typ(t)
					optionToSeq := ctx.OptionToSeq()
					pos, info, errT := optionMeta(n)
					return optionToSeq.Create(opT, typT, pos, info, errT)
				}), true
			}
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// IsComparable encodes whether a value is comparable or not.
//
//	isComp[ e: option[T] ] -> [e] == none ? true : isComp[get(e)]
func (e *OptionEncoding) IsComparable(leafCtx combinators.Context) rt.PF[in.Expr, util.Either[bool, util.CodeWriter[vpr.Exp]]] {
	ctx := optionContext(leafCtx)
	return func(exp in.Expr) (util.Either[bool, util.CodeWriter[vpr.Exp]], bool) {
		t, ok := context.MatchOption(ctx, exp.GetTyp())
		if !ok {
			return util.Either[bool, util.CodeWriter[vpr.Exp]]{}, false
		}
		base := util.MustApply(e.LeafTypeEncoding.IsComparable(leafCtx), exp)
		if _, isLeft := base.Left(); isLeft {
			return base, true
		}
		pos, info, errT := optionMeta(exp)
		// if this is executed, then type parameter must have dynamic comparability
		vT := ctx.Typ(t)
		res := util.FlatMap(ctx.Expression(exp), func(rhs vpr.Exp) util.CodeWriter[vpr.Exp] {
			elem := ctx.IsComparable(in.NewOptionGet(exp, exp.GetInfo()))
			if _, isLeft := elem.Left(); isLeft {
				gobrautil.Violation("An incomparable option entails an incomparable element type.")
			}
			return util.Map(elem.Right(), func(isComp vpr.Exp) vpr.Exp {
				return vpr.NewCondExp(
					vpr.NewEqCmp(rhs, ctx.Option().None(vT, pos, info, errT), pos, info, errT),
					vpr.NewTrueLit(pos, info, errT),
					isComp,
					pos, info, errT,
				)
			})
		})
		return util.Right[bool, util.CodeWriter[vpr.Exp]](res), true
	}
}
