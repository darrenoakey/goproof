// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/equality/EqualityImpl.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
package equality

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	ast "gobra-direct/viper/silver"
)

// EqualityImpl is the Go port of class EqualityImpl extends Equality.
type EqualityImpl struct {
    sourceDomain bool
	equalityDomain *ast.Domain
	equalityFunc   *ast.DomainFunc
	typeVar        *ast.TypeVar
	isUsed         bool
}

// NewEqualityImpl builds the equality domain eagerly, as the Scala private val does.
//
// Generates:
//
//	domain Equality[T] {
//	  function eq(l: T, r: T): Boolean
//
//	  axiom {
//	    forall l: T, r: T :: {eq(l, r)} eq(l, r) <==> l == r
//	  }
//	}
func NewEqualityImpl() *EqualityImpl {return newEqualityImpl(false)}
func NewScopedSourceEqualityImpl()*EqualityImpl{return newEqualityImpl(true)}
func newEqualityImpl(sourceMode bool)*EqualityImpl{
	domainName := names.EqualityDomain

	pos, info, errT := ast.NoPosition, ast.NoInfo, ast.NoTrafos
	typeVar := ast.NewTypeVar("T")
    var typeVarMap rt.Map[*ast.TypeVar,ast.Type]
    var sourceMap ast.ScopedSourceDomainTypeMap1
    if sourceMode{
        var known bool
        sourceMap,known=ast.NewScopedSourceDomainTypeMap1(typeVar,typeVar)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Equality type map"})}
    }else{typeVarMap=rt.MapOf(rt.T2(typeVar,ast.Type(typeVar)))}
	lDecl := ast.NewLocalVarDecl("l", typeVar, pos, info, errT)
	rDecl := ast.NewLocalVarDecl("r", typeVar, pos, info, errT)

    var eqFunc *ast.DomainFunc
    if sourceMode{
        var known bool
        eqFunc,known=ast.NewScopedSourceDomainFuncList(names.EqualityFunc,sourcewriterlist.Literal(lDecl,rDecl),ast.Bool,false,pos,info,domainName,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Equality DomainFunc"})}
    }else{
        eqFunc=ast.NewDomainFunc(names.EqualityFunc, []ast.AnyLocalVarDecl{lDecl, rDecl}, ast.Bool, false, rt.None[string](), pos, info, domainName, errT)
    }
    var eqApp *ast.DomainFuncApp
    if sourceMode{
        eqApp=sourceEqualityApp(eqFunc,sourcewriterlist.Literal[ast.Exp](lDecl.LocalVar(),rDecl.LocalVar()),sourceMap,pos,info,errT)
    }else{eqApp=ast.DomainFuncAppObj.Apply(eqFunc,[]ast.Exp{lDecl.LocalVar(),rDecl.LocalVar()},typeVarMap,pos,info,errT)}
    var eqAxiom *ast.AnonymousDomainAxiom
    if sourceMode{
        vars:=sourcewriterlist.Literal(lDecl,rDecl)
        trigger,known:=ast.ScopedSourceNewLibraryTrigger(sourcewriterlist.Literal[ast.Exp](eqApp),pos,info,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Equality trigger"})}
        triggers:=sourcewriterlist.Literal(trigger)
        body:=ast.NewEqCmp(eqApp,ast.NewEqCmp(lDecl.LocalVar(),rDecl.LocalVar(),pos,info,errT),pos,info,errT)
        q,known:=ast.ScopedSourceNewLibraryForall(vars,triggers,body,pos,info,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Equality quantifier"})}
        eqAxiom=ast.NewAnonymousDomainAxiom(q,pos,info,domainName,errT)
    }else{
	eqAxiom = ast.NewAnonymousDomainAxiom(
		ast.NewForall(
			[]*ast.LocalVarDecl{lDecl, rDecl},
			[]*ast.Trigger{ast.NewTrigger([]ast.Exp{eqApp}, pos, info, errT)},
			ast.NewEqCmp(eqApp, ast.NewEqCmp(lDecl.LocalVar(), rDecl.LocalVar(), pos, info, errT), pos, info, errT),
			pos, info, errT,
		), pos, info, domainName, errT,
	)
    }

    var domain *ast.Domain
    if sourceMode{
        fs:=sourcewriterlist.Literal[*ast.DomainFunc](eqFunc)
        axs:=sourcewriterlist.Literal[ast.DomainAxiom](eqAxiom)
        tv:=sourcewriterlist.Literal[*ast.TypeVar](typeVar)
        var known bool
        domain,known=ast.NewScopedSourceListDomain(domainName,ast.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},pos,info,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source equality Domain"})}
    }else{
        domain=ast.NewDomain(domainName,[]*ast.DomainFunc{eqFunc},[]ast.DomainAxiom{eqAxiom},[]*ast.TypeVar{typeVar},rt.None[rt.Map[string,string]](),pos,info,errT)
    }

	return &EqualityImpl{
		equalityDomain: domain,
		equalityFunc:   eqFunc,
		typeVar:        typeVar,
		isUsed:         false,
        sourceDomain:sourceMode,
	}
}

// Finalize adds the equality domain if it was used, as in the Scala override.
func (e *EqualityImpl) Finalize(addMemberFn func(ast.Member)) {
	if e.isUsed {
		addMemberFn(e.equalityDomain)
	}
}

// Eq returns eq(l, r), where eq(x,y) <==> x == y holds.
func (e *EqualityImpl) Eq(l ast.Exp, r ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp {
	e.isUsed = true
    if e.sourceDomain{
        // Original separate typeVarMap val before func/Seq args.
        map1,known:=ast.NewScopedSourceDomainTypeMap1(e.typeVar,l.Typ())
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Equality application map"})}
        return sourceEqualityApp(e.equalityFunc,sourcewriterlist.Literal[ast.Exp](l,r),map1,pos,info,errT)
    }
	typeVarMap := rt.MapOf(rt.T2(e.typeVar, l.Typ()))
	return ast.DomainFuncAppObj.Apply(e.equalityFunc, []ast.Exp{l, r}, typeVarMap, pos, info, errT)
}

func sourceEqualityApp(fn *ast.DomainFunc,args sourcewriterlist.List[ast.Exp],m ast.ScopedSourceDomainTypeMap1,pos ast.Position,info ast.Info,errT ast.ErrorTrafo)*ast.DomainFuncApp{
    result,known:=ast.ScopedSourceDomainAppList1Apply(fn,args,m,pos,info,errT)
    if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Equality DomainFuncApp"})};return result
}
