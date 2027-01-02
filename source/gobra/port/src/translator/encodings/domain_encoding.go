// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/DomainEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewDomainEncoding passes this
//     encoding as Self so that they see DomainEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns and the
//     translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.Domain(d) / m` first uses context.MatchTyped, then context.MatchAddressability
//     on the extracted type, then context.MatchDomain on that type.
package encodings

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// DomainEncoding is the leaf type encoding for Gobra domain types, their definitions and
// their domain function applications.
type DomainEncoding struct {
	combinators.LeafTypeEncoding
}

var _ combinators.LeafTypeEncoding = (*DomainEncoding)(nil)

// NewDomainEncoding mirrors `new DomainEncoding`.
func NewDomainEncoding() *DomainEncoding {
	e := &DomainEncoding{}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

// domainContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func domainContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("domain encoding applied to an incomplete translator context")
	}
	return ctx
}

// domainMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func domainMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// Typ translates a type into a Viper type: the Viper domain type when exclusive, Ref when shared.
func (e *DomainEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := domainContext(leafCtx)
	return util.NewPartialFunction(
		func(x in.Type) bool {
			x, _ = context.MatchAddressability(x)
			_, ok := context.MatchDomain(ctx, x)
			return ok
		},
		func(x in.Type) vpr.Type {
			x, m := context.MatchAddressability(x)
			domain, ok := context.MatchDomain(ctx, x)
			if !ok {
				panic(rt.NewMatchError(x))
			}
			if m == theory.Exclusive {
				return domainType(domain.Name)
			}
			return vpr.Ref
		},
	)
}

// domainType is the Viper domain type named by domainName, without type arguments.
func domainType(domainName string) *vpr.DomainType {
	return vpr.NewDomainType(domainName, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), nil)
}

// Member translates a Gobra domain definition into a Viper domain with its functions, its
// default-value function and its axioms. As upstream, it does not fall back to the super implementation.
func (e *DomainEncoding) Member(leafCtx combinators.Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	ctx := domainContext(leafCtx)
	return func(x in.Member) (util.MemberWriter[[]vpr.Member], bool) {
		domain, ok := x.(*in.DomainDefinition)
		if !ok {
			return util.MemberWriter[[]vpr.Member]{}, false
		}
        if util.ScopedSourceMemberWriterContext(ctx){return sourceEncodeDomainDefinition(domain,ctx),true}
		domainName := domain.Name
		dPos, dInfo, dErrT := domainMeta(domain)

		funcs := make([]*vpr.DomainFunc, 0, len(domain.Funcs)+1)
		for _, f := range domain.Funcs {
			fPos, fInfo, fErrT := domainMeta(f)
			formalArgs := make([]vpr.AnyLocalVarDecl, len(f.Args))
			for i, arg := range f.Args {
				formalArgs[i] = ctx.Variable(arg)
			}
			resType := ctx.Typ(f.Results.GetTyp())
			funcs = append(funcs, vpr.NewDomainFunc(f.Name.Name, formalArgs, resType, false, rt.None[string](), fPos, fInfo, domainName, fErrT))
		}

		defaultFunc := vpr.NewDomainFunc(
			names.DfltDomainValue(domainName),
			nil,
			domainType(domainName),
			false,
			rt.None[string](),
			dPos, dInfo, domainName, dErrT,
		)
		axiomWriters := make([]util.MemberWriter[vpr.DomainAxiom], len(domain.Axioms))
		for i, ax := range domain.Axioms {
			axPos, axInfo, axErrT := domainMeta(ax)
			// This is MemberLevel.pure, which keeps the remainder of the code writer for the member level.
			body := util.MemberPure(ctx.Expression(ax.Expr))
			axiomWriters[i] = util.Map(body, func(exp vpr.Exp) vpr.DomainAxiom {
				return vpr.NewAnonymousDomainAxiom(exp, axPos, axInfo, domainName, axErrT)
			})
		}

        writer:=util.SequenceWriters(axiomWriters)
        makeDomain:=func(axs []vpr.DomainAxiom)*vpr.Domain{
            return vpr.NewDomain(domainName,append(funcs,defaultFunc),axs,nil,rt.None[rt.Map[string,string]](),dPos,dInfo,dErrT)
        }
        return util.Map(writer,func(axs []vpr.DomainAxiom)[]vpr.Member{return []vpr.Member{makeDomain(axs)}}),true
	}
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// To avoid conflicts with other encodings, a leaf encoding for type T should be defined at:
// (1) exclusive operations on T, which includes literals and default values
func (e *DomainEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	ctx := domainContext(leafCtx)
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		// Scala: first try (e: in.DfltVal) :: ctx.Domain(d) / Exclusive.
		e, typ := context.MatchTyped(x)
		if n, ok := e.(*in.DfltVal); ok {
			t, m := context.MatchAddressability(typ)
			if d, ok := context.MatchDomain(ctx, t); ok && m == theory.Exclusive {
				pos, info, errT := domainMeta(n)
				return util.UnitWriter[util.CodeKind](vpr.Exp(vpr.NewDomainFuncApp(
					names.DfltDomainValue(d.Name),
					nil,
					rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
					pos, info, domainType(d.Name), d.Name, errT,
				))), true
			}
		}

		if n, ok := x.(*in.DomainFunctionCall); ok {
			pos, info, errT := domainMeta(n)
            if n.ScopedSourceCallArgsMarked(){
                return scopedSourceDomainCall(n,ctx,pos,info,errT),true
            }
			argWriters := make([]util.CodeWriter[vpr.Exp], len(n.Args))
			for i, arg := range n.Args {
				argWriters[i] = ctx.Expression(arg)
			}
			return util.Map(util.SequenceWriters(argWriters), func(args []vpr.Exp) vpr.Exp {
				resType := ctx.Typ(n.Typ)
				return vpr.NewDomainFuncApp(
					n.Func.Name,
					args,
					rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
					pos, info, resType, n.Func.DomainName, errT,
				)
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// Actual marked DomainFunctionCall is a non-extractor: caller metadata
// was read before this retained args field and its strict Writer map.
func scopedSourceDomainCall(n *in.DomainFunctionCall,ctx context.Context,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)util.CodeWriter[vpr.Exp]{
    args,known:=n.ScopedSourceCallArgs()
    if !known{panic(scopedSourceDomainCallUnavailable{})}
    writers:=make([]util.CodeWriter[vpr.Exp],args.Len())
    for i:=range writers{writers[i]=ctx.Expression(args.At(i))}
    sequence:=util.ScopedSourceSequenceWriters(in.NewSourceDesugarResultVectorFromMappedResult(writers))
    // Original for-comprehension first binds (args,resType) strictly
    // before the separate actual constructor yield.
    type boundDomainCall struct{
        args in.SourceDesugarResultVector[vpr.Exp]
        typ vpr.Type
    }
    bound:=util.Map(sequence,func(args in.SourceDesugarResultVector[vpr.Exp])*boundDomainCall{
        return &boundDomainCall{args,ctx.Typ(n.Typ)}
    })
    return util.Map(bound,func(b *boundDomainCall)vpr.Exp{
        name:=n.Func.Name
        actual,known:=vpr.ScopedSourceFuncAppFromWriterVector(b.args.SourceEffects())
        if !known{panic(scopedSourceDomainCallUnavailable{})}
        typeMap:=vpr.ScopedSourceDomainEmptyTypeMap()
        app,known:=vpr.ScopedSourceNewDomainApp(name,actual,typeMap,pos,info,b.typ,n.Func.DomainName,errT)
        if !known{panic(scopedSourceDomainCallUnavailable{})}
        return app
    })
}
type scopedSourceDomainCallUnavailable struct{}
func(scopedSourceDomainCallUnavailable)Error()string{return "actual source DomainFunctionCall unavailable"}
