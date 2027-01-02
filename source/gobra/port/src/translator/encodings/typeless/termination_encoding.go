// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/TerminationEncoding.scala.
// Source-only translation, not compiled or tested.
package typeless

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// TerminationEncoding encodes termination measures and owns the termination domains.
type TerminationEncoding struct {
	combinators.Encoding
    sourceMode bool // selected actual TerminationEncoding

	domainName            string
	itfMethod             *vpr.DomainFunc
	nonItfMethod          *vpr.DomainFunc
	termDomain            *vpr.Domain
	wfOrderDomainName     string
	termDomainWFOrderName string
	termDomainWFOrder     *vpr.Domain
}

// NewTerminationEncoding builds the termination domains in Scala initialization order.
func NewTerminationEncoding() *TerminationEncoding{return newTerminationEncoding(false)}
func NewScopedSourceTerminationEncoding()*TerminationEncoding{return newTerminationEncoding(true)}
func newTerminationEncoding(sourceMode bool)*TerminationEncoding{
	e := &TerminationEncoding{sourceMode:sourceMode}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	e.domainName = "TerminationDomain"
    if sourceMode{e.sourceTerminationDomains();return e}
	itfType := vpr.NewDomainType(e.domainName, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), nil)
	e.itfMethod = vpr.NewDomainFunc("ItfMethodMeasure", nil, itfType, false, rt.None[string](), vpr.NoPosition, vpr.NoInfo, e.domainName, vpr.NoTrafos)
	nonItfType := vpr.NewDomainType(e.domainName, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), nil)
	e.nonItfMethod = vpr.NewDomainFunc("NonItfMethodMeasure", nil, nonItfType, false, rt.None[string](), vpr.NoPosition, vpr.NoInfo, e.domainName, vpr.NoTrafos)
	e.termDomain = vpr.NewDomain(e.domainName, []*vpr.DomainFunc{e.itfMethod, e.nonItfMethod}, nil, nil, rt.None[rt.Map[string, string]](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	e.wfOrderDomainName = "WellFoundedOrder"
	e.termDomainWFOrderName = e.domainName + "WellFoundedOrder"
	e.termDomainWFOrder = vpr.NewDomain(
		e.termDomainWFOrderName,
		nil,
		[]vpr.DomainAxiom{
			// decreasing(nonItfMethod, itfMethod)
			e.anonymousAxiom("decreasing", []vpr.Exp{e.nonItfMethodApp(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), e.itfMethodApp(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}),
			// bounded(nonItfMethod)
			e.anonymousAxiom("bounded", []vpr.Exp{e.nonItfMethodApp(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}),
			// bounded(itfMethod)
			e.anonymousAxiom("bounded", []vpr.Exp{e.itfMethodApp(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)}),
		},
		nil,
		rt.None[rt.Map[string, string]](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
	return e
}

// anonymousAxiom mirrors the source's DomainFuncApp and DomainType companion overloads.
func (e *TerminationEncoding) anonymousAxiom(funcName string, args []vpr.Exp) vpr.DomainAxiom {
	typVarMap := rt.MapOf(rt.T2(vpr.NewTypeVar("T"), vpr.Type(vpr.DomainTypeObj.Apply(e.termDomain, rt.EmptyMap[*vpr.TypeVar, vpr.Type]()))))
	app := vpr.NewDomainFuncApp(funcName, args, typVarMap, vpr.NoPosition, vpr.NoInfo, vpr.Bool, e.wfOrderDomainName, vpr.NoTrafos)
	return vpr.NewAnonymousDomainAxiom(app, vpr.NoPosition, vpr.NoInfo, e.termDomainWFOrderName, vpr.NoTrafos)
}

// itfMethodApp mirrors vpr.DomainFuncApp(func = itfMethod, args = Seq.empty, typVarMap = Map.empty).
// Scala default metadata is passed explicitly by the axiom callers.
func (e *TerminationEncoding) itfMethodApp(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
    if e.sourceMode{return sourceTerminationDomainApp(e.itfMethod,pos,info,errT)}
	return vpr.DomainFuncAppObj.Apply(e.itfMethod, nil, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

func (e *TerminationEncoding) nonItfMethodApp(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
    if e.sourceMode{return sourceTerminationDomainApp(e.nonItfMethod,pos,info,errT)}
	return vpr.DomainFuncAppObj.Apply(e.nonItfMethod, nil, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

// terminationCondition implements option(cond map ctx.expression), retaining writer data.
func terminationCondition(cond in.ExprOpt, ctx context.Context) util.CodeWriter[rt.Option[vpr.Exp]] {
	if !cond.Defined {
		return util.UnitWriter[util.CodeKind](rt.None[vpr.Exp]())
	}
	return util.Map(ctx.Expression(cond.Value), func(exp vpr.Exp) rt.Option[vpr.Exp] { return rt.Some(exp) })
}

// Assertion implements the partial function defined only for termination measures.
func (e *TerminationEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	ctx, ok := leafCtx.(context.Context)
	if !ok {
		gobrautil.Violation("termination encoding applied to an incomplete translator context")
	}
	return func(a in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		measure, ok := a.(in.TerminationMeasure)
		if !ok {
			return util.CodeWriter[vpr.Exp]{}, false
		}
		meta := in.Meta(measure)
		pos, info, errT := meta.Position, meta.Info, meta.ErrorTrafo
        if e.sourceMode&&in.ScopedSourceTerminationMeasureMarked(measure){return e.sourceTerminationAssertion(measure,ctx,pos,info,errT),true}

		switch m := measure.(type) {
		// The additional measure item distinguishes interface from concrete methods.
		case in.TupleTerminationMeasure:
			return util.FlatMap(terminationCondition(m.CondOpt(), ctx), func(c rt.Option[vpr.Exp]) util.CodeWriter[vpr.Exp] {
				tuple := m.TupleExprs()
				writers := make([]util.CodeWriter[vpr.Exp], 0, len(tuple))
				for _, elem := range tuple {
					switch x := elem.(type) {
					case in.Expr:
						writers = append(writers, ctx.Expression(x))
					case *in.Access:
						writers = append(writers, e.predicateInstance(x, ctx))
					default:
						gobrautil.Violation("invalid tuple measure argument")
					}
				}
				if e.sourceMode{
                    // Source lastElem val-binding after sequence, then distinct yield.
                    type tupleBinding struct{v []vpr.Exp; lastElem vpr.Exp}
                    bound:=util.Map(util.SequenceWriters(writers),func(v []vpr.Exp)tupleBinding{
                        var lastElem vpr.Exp
                        switch measure.(type){
                        case in.ItfMethodMeasure:lastElem=e.itfMethodApp(pos,info,errT)
                        case in.NonItfMethodMeasure:lastElem=e.nonItfMethodApp(pos,info,errT)
                        default:panic(rt.NewMatchError(measure))
                        }
                        return tupleBinding{v,lastElem}
                    })
                    return util.Map(bound,func(b tupleBinding)vpr.Exp{
                        return vpr.NewDecreasesTuple(append(append([]vpr.Exp{},b.v...),b.lastElem),c,pos,info,errT)
                    })
                }
                return util.Map(util.SequenceWriters(writers), func(v []vpr.Exp) vpr.Exp {
					var lastElem vpr.Exp
					switch measure.(type) {
					case in.ItfMethodMeasure:
						lastElem = e.itfMethodApp(pos, info, errT)
					case in.NonItfMethodMeasure:
						lastElem = e.nonItfMethodApp(pos, info, errT)
					default:
						panic(rt.NewMatchError(measure))
					}
					return vpr.NewDecreasesTuple(append(append([]vpr.Exp{}, v...), lastElem), c, pos, info, errT)
				})
			}), true
		case in.WildcardMeasure:
			return util.Map(terminationCondition(m.CondOpt(), ctx), func(c rt.Option[vpr.Exp]) vpr.Exp {
				return vpr.NewDecreasesWildcard(c, pos, info, errT)
			}), true
		default:
			panic(rt.NewMatchError(measure))
		}
	}
}

// predicateInstance mirrors the source assertion-to-predicate-instance conversion.
func (e *TerminationEncoding) predicateInstance(x *in.Access, ctx context.Context) util.CodeWriter[vpr.Exp] {
	meta := in.Meta(x)
    if e.sourceMode{
        // Actual pap val-binding map (retain original v and cast product),
        // followed by the separate constructor yield. Source loc is read
        // for predicateName and again for args; native Loc has the wider
        // ResourceAccess ABI so restore the actual predicate type each time.
        type predicateBinding struct{v vpr.Exp; pap *vpr.PredicateAccessPredicate}
        bound:=util.Map(ctx.Assertion(x),func(v vpr.Exp)predicateBinding{
            return predicateBinding{v,rt.As[*vpr.PredicateAccessPredicate](v)}
        })
        return util.Map(bound,func(b predicateBinding)vpr.Exp{
            name:=rt.As[*vpr.PredicateAccess](b.pap.Loc()).PredicateName()
            args:=rt.As[*vpr.PredicateAccess](b.pap.Loc()).Args()
            return vpr.NewPredicateInstance(name,args,meta.Position,meta.Info,meta.ErrorTrafo)
        })
    }
    return util.Map(ctx.Assertion(x), func(v vpr.Exp) vpr.Exp {
		pap := rt.As[*vpr.PredicateAccessPredicate](v)
		pa := rt.As[*vpr.PredicateAccess](pap.Loc())
		return vpr.NewPredicateInstance(pa.PredicateName(), pa.Args(), meta.Position, meta.Info, meta.ErrorTrafo)
	})
}

// Finalize adds the two termination domains, in the Scala order.
func (e *TerminationEncoding) Finalize(addMemberFn func(vpr.Member)) {
	addMemberFn(e.termDomain)
	addMemberFn(e.termDomainWFOrder)
}
