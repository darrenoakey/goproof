// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/arrays/ArraysImpl.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
package arrays

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"math/big"

	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	ast "gobra-direct/viper/silver"
)

// ArraysImpl is the Go port of class ArraysImpl extends Arrays: a specialized
// version of the array domain, where the element type is a parameter.
type ArraysImpl struct {
    sourceDomain bool
	// generateDomain is set by genDomain and decides whether finalize emits the domain.
	generateDomain bool
	// members is the lazy Scala val (domain, locFunc, lenFunc), computed on first access.
	members rt.Lazy[rt.Tuple3[*ast.Domain, *ast.DomainFunc, *ast.DomainFunc]]
}

func NewArraysImpl() *ArraysImpl {
	return &ArraysImpl{}
}
func NewScopedSourceArraysImpl()*ArraysImpl{return &ArraysImpl{sourceDomain:true}}

// getDomain returns domain, loc function, and len function (Scala lazy val).
func (a *ArraysImpl) getDomain() (*ast.Domain, *ast.DomainFunc, *ast.DomainFunc) {
	m := a.members.Get(func() rt.Tuple3[*ast.Domain, *ast.DomainFunc, *ast.DomainFunc] {
		return rt.T3(a.genDomain())
	})
	return m.F1, m.F2, m.F3
}

// genDomain generates the ShArray domain:
//
//	domain SharedArray[T] {
//	  function loc(a: SharedArray, i: Int): T
//	  function len(a: SharedArray): Int
//	  function first(r: T): SharedArray
//	  function second(r: T): Int
//
//	  axiom {
//	    forall a: SharedArray, i: Int :: {loc(a, i)} 0 <= i && i < len(a) ==> first(loc(a, i)) == a && second(loc(a, i)) == i
//	  }
//
//	  axiom {
//	    forall a: SharedArray :: {len(a)} len(a) >= 0
//	  }
//	}
func (a *ArraysImpl) genDomain() (*ast.Domain, *ast.DomainFunc, *ast.DomainFunc) {
	domainName := names.SharedArrayDomain
	pos, info, errT := ast.NoPosition, ast.NoInfo, ast.NoTrafos
	typeVar := ast.NewTypeVar("T")
    var typeVarMap rt.Map[*ast.TypeVar,ast.Type]
    var sourceTypeVarMap ast.ScopedSourceDomainTypeMap1
    var typeVars []*ast.TypeVar
    var domainType *ast.DomainType
    if a.sourceDomain{
        var known bool
        domainType,known=ast.NewScopedSourceSingletonDomainType(domainName,typeVar,typeVar)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array generated DomainType"})}
        sourceTypeVarMap,known=ast.ScopedSourceDomainTypePartialMap(domainType)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array partial map"})}
    }else{
        typeVarMap=rt.MapOf(rt.T2(typeVar,ast.Type(typeVar)))
        typeVars=[]*ast.TypeVar{typeVar}
        domainType=ast.NewDomainType(domainName,typeVarMap,typeVars)
    }

	aDecl := ast.NewLocalVarDecl("a", domainType, pos, info, errT)
	aVar := aDecl.LocalVar()
	rDecl := ast.NewLocalVarDecl("r", typeVar, pos, info, errT)
	iDecl := ast.NewLocalVarDecl("i", ast.Int, pos, info, errT)
	iVar := iDecl.LocalVar()

	noInterpretation := rt.None[string]()
    var locFunc *ast.DomainFunc
    if a.sourceDomain{
        var known bool
        locFunc,known=ast.NewScopedSourceDomainFuncList(domainName+"loc",sourcewriterlist.Literal(aDecl,iDecl),typeVar,false,pos,info,domainName,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array DomainFunc"})}
    }else{
	locFunc = ast.NewDomainFunc(domainName+"loc", []ast.AnyLocalVarDecl{aDecl, iDecl}, typeVar, false, noInterpretation, pos, info, domainName, errT)
    }
    var lenFunc *ast.DomainFunc
    if a.sourceDomain{
        var known bool
        lenFunc,known=ast.NewScopedSourceDomainFuncList(domainName+"len",sourcewriterlist.Literal(aDecl),ast.Int,false,pos,info,domainName,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array DomainFunc"})}
    }else{
	lenFunc = ast.NewDomainFunc(domainName+"len", []ast.AnyLocalVarDecl{aDecl}, ast.Int, false, noInterpretation, pos, info, domainName, errT)
    }
    var firstFunc *ast.DomainFunc
    if a.sourceDomain{
        var known bool
        firstFunc,known=ast.NewScopedSourceDomainFuncList(domainName+"first",sourcewriterlist.Literal(rDecl),domainType,false,pos,info,domainName,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array DomainFunc"})}
    }else{
	firstFunc = ast.NewDomainFunc(domainName+"first", []ast.AnyLocalVarDecl{rDecl}, domainType, false, noInterpretation, pos, info, domainName, errT)
    }
    var secondFunc *ast.DomainFunc
    if a.sourceDomain{
        var known bool
        secondFunc,known=ast.NewScopedSourceDomainFuncList(domainName+"second",sourcewriterlist.Literal(rDecl),ast.Int,false,pos,info,domainName,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array DomainFunc"})}
    }else{
	secondFunc = ast.NewDomainFunc(domainName+"second", []ast.AnyLocalVarDecl{rDecl}, ast.Int, false, noInterpretation, pos, info, domainName, errT)
    }

    var injectivity,lenNonNeg ast.DomainAxiom
    if a.sourceDomain{
        // Original same source typeVarMap val reused for all four calls.
        locApp:=sourceArrayListApp(locFunc,sourcewriterlist.Literal[ast.Exp](aVar,iVar),sourceTypeVarMap,pos,info,errT)
        lenApp:=sourceArrayListApp(lenFunc,sourcewriterlist.Literal[ast.Exp](aVar),sourceTypeVarMap,pos,info,errT)
        // Actual Forall first two native-held arguments precede body
        // construction. First/second applications are independently
        // demanded inside original right And, after condition.
        injectivity=ast.NewAnonymousDomainAxiom(sourceArrayForall(
            sourcewriterlist.Literal(aDecl,iDecl),sourcewriterlist.Literal(sourceArrayTrigger(sourcewriterlist.Literal[ast.Exp](locApp),pos,info,errT)),
            ast.NewImplies(
                ast.NewAnd(ast.NewLeCmp(ast.NewIntLit(big.NewInt(0),pos,info,errT),iVar,pos,info,errT),ast.NewLtCmp(iVar,lenApp,pos,info,errT),pos,info,errT),
                ast.NewAnd(
                    ast.NewEqCmp(sourceArrayListApp(firstFunc,sourcewriterlist.Literal[ast.Exp](locApp),sourceTypeVarMap,pos,info,errT),aVar,pos,info,errT),
                    ast.NewEqCmp(sourceArrayListApp(secondFunc,sourcewriterlist.Literal[ast.Exp](locApp),sourceTypeVarMap,pos,info,errT),iVar,pos,info,errT),pos,info,errT),
                pos,info,errT),pos,info,errT),pos,info,domainName,errT)
        lenNonNeg=ast.NewAnonymousDomainAxiom(sourceArrayForall(
            sourcewriterlist.Literal(aDecl),sourcewriterlist.Literal(sourceArrayTrigger(sourcewriterlist.Literal[ast.Exp](lenApp),pos,info,errT)),
            ast.NewGeCmp(lenApp,ast.NewIntLit(big.NewInt(0),pos,info,errT),pos,info,errT),pos,info,errT),pos,info,domainName,errT)
    }else{
	locFuncApp := ast.DomainFuncAppObj.Apply(locFunc, []ast.Exp{aVar, iVar}, typeVarMap, pos, info, errT)
	lenFuncApp := ast.DomainFuncAppObj.Apply(lenFunc, []ast.Exp{aVar}, typeVarMap, pos, info, errT)
	firstFuncApp := ast.DomainFuncAppObj.Apply(firstFunc, []ast.Exp{locFuncApp}, typeVarMap, pos, info, errT)
	secondFuncApp := ast.DomainFuncAppObj.Apply(secondFunc, []ast.Exp{locFuncApp}, typeVarMap, pos, info, errT)

	inBounds := ast.NewAnd(ast.NewLeCmp(ast.NewIntLit(big.NewInt(0), pos, info, errT), iVar, pos, info, errT), ast.NewLtCmp(iVar, lenFuncApp, pos, info, errT), pos, info, errT)
	projections := ast.NewAnd(ast.NewEqCmp(firstFuncApp, aVar, pos, info, errT), ast.NewEqCmp(secondFuncApp, iVar, pos, info, errT), pos, info, errT)
	injectivity = ast.NewAnonymousDomainAxiom(ast.NewForall(
		[]*ast.LocalVarDecl{aDecl, iDecl}, []*ast.Trigger{ast.NewTrigger([]ast.Exp{locFuncApp}, pos, info, errT)},
		ast.NewImplies(inBounds, projections, pos, info, errT), pos, info, errT,
	), pos, info, domainName, errT)
	lenNonNeg = ast.NewAnonymousDomainAxiom(ast.NewForall(
		[]*ast.LocalVarDecl{aDecl}, []*ast.Trigger{ast.NewTrigger([]ast.Exp{lenFuncApp}, pos, info, errT)},
		ast.NewGeCmp(lenFuncApp, ast.NewIntLit(big.NewInt(0), pos, info, errT), pos, info, errT), pos, info, errT,
	), pos, info, domainName, errT)
    }

    var domain *ast.Domain
    if a.sourceDomain{
        // Original named arguments typVars then functions then axioms.
        tv:=sourcewriterlist.Literal[*ast.TypeVar](typeVar)
        fs:=sourcewriterlist.Literal[*ast.DomainFunc](locFunc,lenFunc,firstFunc,secondFunc)
        axs:=sourcewriterlist.Literal[ast.DomainAxiom](injectivity,lenNonNeg)
        var known bool
        domain,known=ast.NewScopedSourceListDomain(domainName,ast.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},pos,info,errT)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source array Domain"})}
    }else{
        domain=ast.NewDomain(domainName,[]*ast.DomainFunc{locFunc,lenFunc,firstFunc,secondFunc},[]ast.DomainAxiom{injectivity,lenNonNeg},typeVars,rt.None[rt.Map[string,string]](),pos,info,errT)
    }
	a.generateDomain = true
	return domain, locFunc, lenFunc
}

// Typ returns the type of the array domain.
func (a *ArraysImpl) Typ(t ast.Type) ast.Type {
	domain, _, _ := a.getDomain()
    if a.sourceDomain{
        result,known:=ast.NewScopedSourceSingletonDomainTypeOf(domain,ast.NewTypeVar("T"),t)
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array DomainType apply"})};return result
    }
	return ast.DomainTypeObj.Apply(domain, rt.MapOf(rt.T2(ast.NewTypeVar("T"), t)))
}

// Loc is the getter for the array domain.
func (a *ArraysImpl) Loc(arr ast.Exp, i ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp {
	_, locFunc, _ := a.getDomain()
    if a.sourceDomain{
        args:=sourcewriterlist.Literal[ast.Exp](arr,i)
        mapping,known:=ast.ScopedSourceDomainTypeFullMap(rt.As[*ast.DomainType](arr.Typ()))
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array application map"})}
        return sourceArrayListApp(locFunc,args,mapping,pos,info,errT)
    }
	mapping := rt.As[*ast.DomainType](arr.Typ()).TypVarsMap()
	return ast.DomainFuncAppObj.Apply(locFunc, []ast.Exp{arr, i}, mapping, pos, info, errT)
}

// Len is the length for the array domain.
func (a *ArraysImpl) Len(arr ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp {
	_, _, lenFunc := a.getDomain()
    if a.sourceDomain{
        args:=sourcewriterlist.Literal[ast.Exp](arr)
        mapping,known:=ast.ScopedSourceDomainTypeFullMap(rt.As[*ast.DomainType](arr.Typ()))
        if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array application map"})}
        return sourceArrayListApp(lenFunc,args,mapping,pos,info,errT)
    }
	mapping := rt.As[*ast.DomainType](arr.Typ()).TypVarsMap()
	return ast.DomainFuncAppObj.Apply(lenFunc, []ast.Exp{arr}, mapping, pos, info, errT)
}

// Finalize adds the domain only if it was generated, as in the Scala override.
func (a *ArraysImpl) Finalize(addMemberFn func(ast.Member)) {
	if a.generateDomain {
		domain, _, _ := a.getDomain()
		addMemberFn(domain)
	}
}

func sourceArrayListApp(fn *ast.DomainFunc,args sourcewriterlist.List[ast.Exp],m ast.ScopedSourceDomainTypeMap1,pos ast.Position,info ast.Info,errT ast.ErrorTrafo)*ast.DomainFuncApp{
    result,known:=ast.ScopedSourceDomainAppList1Apply(fn,args,m,pos,info,errT)
    if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array DomainFuncApp"})};return result
}

func sourceArrayTrigger(terms sourcewriterlist.List[ast.Exp],pos ast.Position,info ast.Info,errT ast.ErrorTrafo)*ast.Trigger{
    result,known:=ast.ScopedSourceNewLibraryTrigger(terms,pos,info,errT)
    if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array trigger"})};return result
}
func sourceArrayForall(vars sourcewriterlist.List[*ast.LocalVarDecl],triggers sourcewriterlist.List[*ast.Trigger],body ast.Exp,pos ast.Position,info ast.Info,errT ast.ErrorTrafo)*ast.Forall{
    result,known:=ast.ScopedSourceNewLibraryForall(vars,triggers,body,pos,info,errT)
    if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source Array Forall"})};return result
}
