// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/options/OptionImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Semantics note: every Scala `private lazy val` (OptionImpl.scala L27-187) is an rt.Lazy field read through an
// accessor, so nothing is built before first use. The axioms call the public methods (Get, IsNone, None, Some), as
// the Scala axioms do, and so also set generateDomain when they are forced.
//
// Dependencies:
//   - gobra-direct/viper/silver (flat): NewTypeVar, NewDomainType (Scala DomainType(name, map)(typVars)),
//     DomainTypeObj.Apply (Scala DomainType(domain, map)), NewDomainFunc, DomainFuncAppObj.Apply (Scala
//     DomainFuncApp(func, args, map)), NewDomain, NewAnonymousDomainAxiom, NewForall, NewExists, NewTrigger, NewAnd,
//     NewOr, NewNot, NewImplies, NewEqCmp, NewLocalVarDecl, LocalVarDecl.LocalVar, Exp.Typ, Bool.
//   - gobra-direct/viper/rt: Lazy, Map, MapOf, T2, None.
package options

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/sourcewriterlist"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// domainName is the Viper domain of options.
const domainName = "Option"

// Scala default arguments (NoPosition, NoInfo, NoTrafos).
var (
	np = vpr.NoPosition
	ni = vpr.NoInfo
	nt = vpr.NoTrafos
)

// OptionImpl mirrors class OptionImpl extends Options.
type OptionImpl struct {
    sourceDomain bool
	typeVar    *vpr.TypeVar
	domainType *vpr.DomainType

	// generateDomain decides whether finalize emits the domain.
	generateDomain bool

	// Scala lazy vals, computed on first access.
	optSomeFuncLazy           rt.Lazy[*vpr.DomainFunc]
	optNoneFuncLazy           rt.Lazy[*vpr.DomainFunc]
	optGetFuncLazy            rt.Lazy[*vpr.DomainFunc]
	optIsNoneFuncLazy         rt.Lazy[*vpr.DomainFunc]
	optGetSomeAxiomLazy       rt.Lazy[vpr.DomainAxiom]
	optSomeGetAxiomLazy       rt.Lazy[vpr.DomainAxiom]
	optIsNoneNoneAxiomLazy    rt.Lazy[vpr.DomainAxiom]
	optTypeExistenceAxiomLazy rt.Lazy[vpr.DomainAxiom]
	domainLazy                rt.Lazy[*vpr.Domain]
}

// NewOptionImpl sets the strict Scala vals typeVar and domainType (OptionImpl.scala L13-14).
func NewOptionImpl() *OptionImpl {
	typeVar := vpr.NewTypeVar("T")
	domainType := vpr.NewDomainType(domainName, typVarMap(typeVar, typeVar), []*vpr.TypeVar{typeVar})
	return &OptionImpl{typeVar: typeVar, domainType: domainType}
}

// optSomeFunc is Scala `lazy val optSome_func`: function optSome(e : T) : Option[T]
func (o *OptionImpl) optSomeFunc() *vpr.DomainFunc {
	return o.optSomeFuncLazy.Get(func() *vpr.DomainFunc {
        if o.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList("optSome",sourcewriterlist.Literal(localVarDecl("e",o.typeVar)),o.domainType,false,np,ni,domainName,nt)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFunc"})};return result
        }
		return vpr.NewDomainFunc("optSome", []vpr.AnyLocalVarDecl{localVarDecl("e", o.typeVar)}, o.domainType, false, rt.None[string](), np, ni, domainName, nt)
	})
}

// optNoneFunc is Scala `lazy val optNone_func`: function optNone() : Option[T]
func (o *OptionImpl) optNoneFunc() *vpr.DomainFunc {
	return o.optNoneFuncLazy.Get(func() *vpr.DomainFunc {
        if o.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList("optNone",sourcewriterlist.Nil[*vpr.LocalVarDecl](),o.domainType,false,np,ni,domainName,nt)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFunc"})};return result
        }
		return vpr.NewDomainFunc("optNone", []vpr.AnyLocalVarDecl{}, o.domainType, false, rt.None[string](), np, ni, domainName, nt)
	})
}

// optGetFunc is Scala `lazy val optGet_func`: function optGet(o : Option[T]) : T
func (o *OptionImpl) optGetFunc() *vpr.DomainFunc {
	return o.optGetFuncLazy.Get(func() *vpr.DomainFunc {
        if o.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList("optGet",sourcewriterlist.Literal(localVarDecl("o",o.domainType)),o.typeVar,false,np,ni,domainName,nt)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFunc"})};return result
        }
		return vpr.NewDomainFunc("optGet", []vpr.AnyLocalVarDecl{localVarDecl("o", o.domainType)}, o.typeVar, false, rt.None[string](), np, ni, domainName, nt)
	})
}

// optIsNoneFunc is Scala `lazy val optIsNone_func`: function optIsNone(o : Option[T]) : Bool
func (o *OptionImpl) optIsNoneFunc() *vpr.DomainFunc {
	return o.optIsNoneFuncLazy.Get(func() *vpr.DomainFunc {
        if o.sourceDomain{
            result,known:=vpr.NewScopedSourceDomainFuncList("optIsNone",sourcewriterlist.Literal(localVarDecl("o",o.domainType)),vpr.Bool,false,np,ni,domainName,nt)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFunc"})};return result
        }
		return vpr.NewDomainFunc("optIsNone", []vpr.AnyLocalVarDecl{localVarDecl("o", o.domainType)}, vpr.Bool, false, rt.None[string](), np, ni, domainName, nt)
	})
}

// optGetSomeAxiom is Scala `lazy val optGet_some_axiom`: axiom forall e : T :: { optSome(e) } optGet(optSome(e)) == e && !optIsNone(optSome(e))
func (o *OptionImpl) optGetSomeAxiom() vpr.DomainAxiom {
	return o.optGetSomeAxiomLazy.Get(func() vpr.DomainAxiom {
		eDecl := localVarDecl("e", o.typeVar)
		expr := o.Some(eDecl.LocalVar(), np, ni, nt)
        if o.sourceDomain{
            return vpr.NewAnonymousDomainAxiom(sourceOptionForall(
                sourcewriterlist.Literal(eDecl),sourcewriterlist.Literal(sourceOptionTrigger(sourcewriterlist.Literal[vpr.Exp](expr))),
                vpr.NewAnd(vpr.NewEqCmp(o.Get(expr,o.typeVar,np,ni,nt),eDecl.LocalVar(),np,ni,nt),vpr.NewNot(o.IsNone(expr,o.typeVar,np,ni,nt),np,ni,nt),np,ni,nt),
            ),np,ni,domainName,nt)
        }
		return vpr.NewAnonymousDomainAxiom(
			vpr.NewForall(
				[]*vpr.LocalVarDecl{eDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{expr}, np, ni, nt)},
				vpr.NewAnd(
					vpr.NewEqCmp(o.Get(expr, o.typeVar, np, ni, nt), eDecl.LocalVar(), np, ni, nt),
					vpr.NewNot(o.IsNone(expr, o.typeVar, np, ni, nt), np, ni, nt),
					np, ni, nt,
				),
				np, ni, nt,
			),
			np, ni, domainName, nt,
		)
	})
}

// optSomeGetAxiom is Scala `lazy val optSome_get_axiom`: axiom forall o : Option[T] :: { optGet(o) } !optIsNone(o) ==> o == optSome(optGet(o))
func (o *OptionImpl) optSomeGetAxiom() vpr.DomainAxiom {
	return o.optSomeGetAxiomLazy.Get(func() vpr.DomainAxiom {
		oDecl := localVarDecl("o", o.domainType)
		expr := o.Get(oDecl.LocalVar(), o.typeVar, np, ni, nt)
        if o.sourceDomain{
            return vpr.NewAnonymousDomainAxiom(sourceOptionForall(
                sourcewriterlist.Literal(oDecl),sourcewriterlist.Literal(sourceOptionTrigger(sourcewriterlist.Literal[vpr.Exp](expr))),
                vpr.NewImplies(vpr.NewNot(o.IsNone(oDecl.LocalVar(),o.typeVar,np,ni,nt),np,ni,nt),vpr.NewEqCmp(oDecl.LocalVar(),o.Some(expr,np,ni,nt),np,ni,nt),np,ni,nt),
            ),np,ni,domainName,nt)
        }
		return vpr.NewAnonymousDomainAxiom(
			vpr.NewForall(
				[]*vpr.LocalVarDecl{oDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{expr}, np, ni, nt)},
				vpr.NewImplies(
					vpr.NewNot(o.IsNone(oDecl.LocalVar(), o.typeVar, np, ni, nt), np, ni, nt),
					vpr.NewEqCmp(oDecl.LocalVar(), o.Some(expr, np, ni, nt), np, ni, nt),
					np, ni, nt,
				),
				np, ni, nt,
			),
			np, ni, domainName, nt,
		)
	})
}

// optIsNoneNoneAxiom is Scala `lazy val optIsNone_none_axiom`: axiom optIsNone(optNone())
func (o *OptionImpl) optIsNoneNoneAxiom() vpr.DomainAxiom {
	return o.optIsNoneNoneAxiomLazy.Get(func() vpr.DomainAxiom {
		return vpr.NewAnonymousDomainAxiom(
			o.IsNone(o.None(o.typeVar, np, ni, nt), o.typeVar, np, ni, nt),
			np, ni, domainName, nt,
		)
	})
}

// optTypeExistenceAxiom is Scala `lazy val optType_existence_axiom`: axiom forall o : Option[T] :: { optIsNone(o) } o == optNone() || exists e : T :: { optSome(e) } o == optSome(e)
func (o *OptionImpl) optTypeExistenceAxiom() vpr.DomainAxiom {
	return o.optTypeExistenceAxiomLazy.Get(func() vpr.DomainAxiom {
		oDecl := localVarDecl("o", o.domainType)
		eDecl := localVarDecl("e", o.typeVar)
		expr := o.Some(eDecl.LocalVar(), np, ni, nt)
        if o.sourceDomain{
            return vpr.NewAnonymousDomainAxiom(sourceOptionForall(
                sourcewriterlist.Literal(oDecl),sourcewriterlist.Literal(sourceOptionTrigger(sourcewriterlist.Literal[vpr.Exp](o.IsNone(oDecl.LocalVar(),o.typeVar,np,ni,nt)))),
                vpr.NewOr(
                    vpr.NewEqCmp(oDecl.LocalVar(),o.None(o.typeVar,np,ni,nt),np,ni,nt),
                    sourceOptionExists(sourcewriterlist.Literal(eDecl),sourcewriterlist.Literal(sourceOptionTrigger(sourcewriterlist.Literal[vpr.Exp](expr))),vpr.NewEqCmp(oDecl.LocalVar(),expr,np,ni,nt)),
                    np,ni,nt),
            ),np,ni,domainName,nt)
        }
		return vpr.NewAnonymousDomainAxiom(
			vpr.NewForall(
				[]*vpr.LocalVarDecl{oDecl},
				[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{o.IsNone(oDecl.LocalVar(), o.typeVar, np, ni, nt)}, np, ni, nt)},
				vpr.NewOr(
					vpr.NewEqCmp(oDecl.LocalVar(), o.None(o.typeVar, np, ni, nt), np, ni, nt),
					vpr.NewExists(
						[]*vpr.LocalVarDecl{eDecl},
						[]*vpr.Trigger{vpr.NewTrigger([]vpr.Exp{expr}, np, ni, nt)},
						vpr.NewEqCmp(oDecl.LocalVar(), expr, np, ni, nt),
						np, ni, nt,
					),
					np, ni, nt,
				),
				np, ni, nt,
			),
			np, ni, domainName, nt,
		)
	})
}

// domain is Scala `lazy val domain` (OptionImpl.scala, the Option[T] domain with its four functions and four axioms).
func (o *OptionImpl) domain() *vpr.Domain {
	return o.domainLazy.Get(func() *vpr.Domain {
        if o.sourceDomain{
            fs:=sourcewriterlist.Literal[*vpr.DomainFunc](o.optSomeFunc(),o.optNoneFunc(),o.optGetFunc(),o.optIsNoneFunc())
            axs:=sourcewriterlist.Literal[vpr.DomainAxiom](o.optGetSomeAxiom(),o.optSomeGetAxiom(),o.optIsNoneNoneAxiom(),o.optTypeExistenceAxiom())
            tv:=sourcewriterlist.Literal[*vpr.TypeVar](o.typeVar)
            d,known:=vpr.NewScopedSourceListDomain(domainName,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},np,ni,nt)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source OptionImpl Domain"})}
            return d
        }
		return vpr.NewDomain(
			domainName,
			[]*vpr.DomainFunc{o.optSomeFunc(), o.optNoneFunc(), o.optGetFunc(), o.optIsNoneFunc()},
			[]vpr.DomainAxiom{o.optGetSomeAxiom(), o.optSomeGetAxiom(), o.optIsNoneNoneAxiom(), o.optTypeExistenceAxiom()},
			[]*vpr.TypeVar{o.typeVar},
			rt.None[rt.Map[string, string]](),
			np, ni, nt,
		)
	})
}

// Get is a function application of "optGet[Option[t]](exp)".
func (o *OptionImpl) Get(exp vpr.Exp, t vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	o.generateDomain = true
    if o.sourceDomain{
        fn:=o.optGetFunc()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{exp})
        map1,known:=vpr.NewScopedSourceDomainTypeMap1(o.typeVar,t)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(o.optGetFunc(), []vpr.Exp{exp}, typVarMap(o.typeVar, t), pos, info, errT)
}

// IsNone is a function application of "optIsNone".
func (o *OptionImpl) IsNone(exp vpr.Exp, t vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	o.generateDomain = true
    if o.sourceDomain{
        fn:=o.optIsNoneFunc()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{exp})
        map1,known:=vpr.NewScopedSourceDomainTypeMap1(o.typeVar,t)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(o.optIsNoneFunc(), []vpr.Exp{exp}, typVarMap(o.typeVar, t), pos, info, errT)
}

// None is a function application of "optNone[Option[t]]()".
func (o *OptionImpl) None(t vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	o.generateDomain = true
    if o.sourceDomain{
        fn:=o.optNoneFunc()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{})
        map1,known:=vpr.NewScopedSourceDomainTypeMap1(o.typeVar,t)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(o.optNoneFunc(), []vpr.Exp{}, typVarMap(o.typeVar, t), pos, info, errT)
}

// Some is a function application of "optSome".
func (o *OptionImpl) Some(exp vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	o.generateDomain = true
    if o.sourceDomain{
        fn:=o.optSomeFunc()
        args:=in.NewSourceDesugarResultVectorFromMappedResult([]vpr.Exp{exp})
        map1,known:=vpr.NewScopedSourceDomainTypeMap1(o.typeVar,exp.Typ())
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option application map"})}
        result,known:=vpr.ScopedSourceDomainAppVec1Apply(fn,args.SourceEffects(),map1,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainFuncApp"})};return result
    }
	return vpr.DomainFuncAppObj.Apply(o.optSomeFunc(), []vpr.Exp{exp}, typVarMap(o.typeVar, exp.Typ()), pos, info, errT)
}

// Typ gives the Viper domain type of options.
func (o *OptionImpl) Typ(t vpr.Type) *vpr.DomainType {
	o.generateDomain = true
    if o.sourceDomain{
        domain:=o.domain()
        result,known:=vpr.NewScopedSourceSingletonDomainTypeOf(domain,o.typeVar,t)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option DomainType apply"})};return result
    }
	return vpr.DomainTypeObj.Apply(o.domain(), typVarMap(o.typeVar, t))
}

// Finalize emits the domain if any option operation was used.
func (o *OptionImpl) Finalize(addMemberFn func(vpr.Member)) {
	if o.generateDomain {
		addMemberFn(o.domain())
	}
}

// typVarMap is the Scala `Map(typeVar -> t)`. rt.Map compares type variables by content, as Scala does.
func typVarMap(typeVar *vpr.TypeVar, t vpr.Type) rt.Map[*vpr.TypeVar, vpr.Type] {
	return rt.MapOf(rt.T2(typeVar, t))
}

// localVarDecl is the Scala `LocalVarDecl(name, typ)()` with default meta.
func localVarDecl(name string, t vpr.Type) *vpr.LocalVarDecl {
	return vpr.NewLocalVarDecl(name, t, np, ni, nt)
}

func NewScopedSourceOptionImpl()*OptionImpl{
    typeVar:=vpr.NewTypeVar("T")
    domainType,known:=vpr.NewScopedSourceSingletonDomainType(domainName,typeVar,typeVar)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option eager DomainType"})}
    return &OptionImpl{typeVar:typeVar,domainType:domainType,sourceDomain:true}
}

func sourceOptionTrigger(terms sourcewriterlist.List[vpr.Exp])*vpr.Trigger{
    result,known:=vpr.ScopedSourceNewLibraryTrigger(terms,np,ni,nt)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option Trigger"})};return result
}
func sourceOptionForall(vars sourcewriterlist.List[*vpr.LocalVarDecl],triggers sourcewriterlist.List[*vpr.Trigger],body vpr.Exp)*vpr.Forall{
    result,known:=vpr.ScopedSourceNewLibraryForall(vars,triggers,body,np,ni,nt)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option Forall"})};return result
}
func sourceOptionExists(vars sourcewriterlist.List[*vpr.LocalVarDecl],triggers sourcewriterlist.List[*vpr.Trigger],body vpr.Exp)*vpr.Exists{
    result,known:=vpr.ScopedSourceNewLibraryExists(vars,triggers,body,np,ni,nt)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Option Exists"})};return result
}
