// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/structs/SharedStructComponentImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - Viper nodes are pointers. Scala's empty argument lists `()` stand for NoPosition, NoInfo and
//     NoTrafos, which are explicit here.
//   - vpr.DomainFuncAppObj.Apply and vpr.DomainTypeObj.Apply are the companion constructors that take
//     the domain function and the domain.
package structs

import (
	"fmt"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/context"
	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	vpr "gobra-direct/viper/silver"
)

// One immutable cell of SharedStructComponentImpl.genDomains.
type sharedStructDomainCons struct{
    head *vpr.Domain
    tail *sharedStructDomainCons
}

// SharedStructComponentImpl is the Scala class SharedStructComponentImpl extends SharedStructComponent.
//
// Right now, this is just a tuples domain with an additional injectivity axiom to enable quantified permissions.
// Because of the injectivity axiom, the constructor has to be removed. Otherwise the axioms are inconsistent.
type SharedStructComponentImpl struct {
	// sharedStructComponent provides the trait's default ConvertToExclusive and AddressFootprint.
	sharedStructComponent

	// genDomains holds the generated domains, newest first (Scala prepends to a List).
	genDomains *sharedStructDomainCons
	genArities map[int]struct{}
	domains    map[int]*vpr.Domain
	gets       map[arityIndex]*vpr.DomainFunc
}

// arityIndex is the Scala key (index, arity) of `gets`.
type arityIndex struct {
	idx   int
	arity int
}

var _ SharedStructComponent = (*SharedStructComponentImpl)(nil)

// NewSharedStructComponentImpl mirrors `new SharedStructComponentImpl`.
func NewSharedStructComponentImpl() *SharedStructComponentImpl {
	return &SharedStructComponentImpl{
		genArities: map[int]struct{}{},
		domains:    map[int]*vpr.Domain{},
		gets:       map[arityIndex]*vpr.DomainFunc{},
	}
}

// Finalize mirrors override def finalize(addMemberFn): genDomains foreach addMemberFn.
func (c *SharedStructComponentImpl) Finalize(addMemberFn func(vpr.Member)) {
	for cell:=c.genDomains;cell!=nil;cell=cell.tail {
		addMemberFn(cell.head)
	}
}

// genDomain generates:
//
//	domain SharedStruct[T1, ..., TN] {
//	  function get1ofN(x: SharedStruct): T1
//	  ...
//	  function getNofN(x: SharedStruct): T2
//	  function rev1ofN(v1: T1): SharedStruct
//	  ...
//	  function revNofN(vN: TN): SharedStruct
//
//	  axiom {
//	    forall x: SharedStruct, y: SharedStruct :: {eq(x, y)} eq(x,y) <==> get1OfN(x) == get1ofN(y) && ... && getNofN(x) == getNofN(y)
//	  }
//
//	  axiom {
//	    forall x: SharedStruct :: {get1ofN(x)} rev1ofN(get1ofN(x)) == x
//	  }
//
//	  ...
//
//	  axiom {
//	    forall x: SharedStruct :: {getNofN(x)} revNofN(getNofN(x)) == x
//	  }
//	}
func (c *SharedStructComponentImpl) genDomain(arity int, ctx context.Context) {
	np, ni, nt := vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos

	domainName := fmt.Sprintf("%s%d", names.SharedStructDomain, arity)
	typeVars := make([]*vpr.TypeVar, arity)
	for i := range typeVars {
		typeVars[i] = vpr.NewTypeVar(fmt.Sprintf("T%d", i))
	}
	typeVarMap := rt.MapOf(rt.Zip(typeVars, rt.Up[vpr.Type](typeVars))...)
	domainType := vpr.NewDomainType(domainName, typeVarMap, typeVars)
	xDecl := vpr.NewLocalVarDecl("x", domainType, np, ni, nt)
	x := xDecl.LocalVar()
	yDecl := vpr.NewLocalVarDecl("y", domainType, np, ni, nt)
	y := yDecl.LocalVar()

	domainFunc := func(name string, arg *vpr.LocalVarDecl, typ vpr.Type) *vpr.DomainFunc {
		return vpr.NewDomainFunc(name, []vpr.AnyLocalVarDecl{arg}, typ, false, rt.None[string](), np, ni, domainName, nt)
	}
	apply := func(f *vpr.DomainFunc, arg vpr.Exp) vpr.Exp {
		return vpr.DomainFuncAppObj.Apply(f, []vpr.Exp{arg}, typeVarMap, np, ni, nt)
	}
    // Source SharedStructComponentImpl.scala48–88: each Range.map is
    // completed before the next source val. In particular getApps and
    // getAppTriggers are retained once for the injectivity axioms.
    vsDecl:=make([]*vpr.LocalVarDecl,arity)
    for i:=range typeVars{
        vsDecl[i]=vpr.NewLocalVarDecl(fmt.Sprintf("v%d",i),typeVars[i],np,ni,nt)
    }
    getFuncs:=make([]*vpr.DomainFunc,arity)
    for i:=range typeVars{
        getFuncs[i]=domainFunc(fmt.Sprintf("%sget%dof%d",names.SharedStructDomain,i,arity),xDecl,typeVars[i])
    }
    getApps:=make([]vpr.Exp,arity)
    for i,f:=range getFuncs{
        getApps[i]=apply(f,x)
    }
    getAppTriggers:=make([]*vpr.Trigger,arity)
    for i,g:=range getApps{
        getAppTriggers[i]=vpr.NewTrigger([]vpr.Exp{g},np,ni,nt)
    }
    revFuncs:=make([]*vpr.DomainFunc,arity)
    for i:=range typeVars{
        revFuncs[i]=domainFunc(fmt.Sprintf("%srev%dof%d",names.SharedStructDomain,i,arity),vsDecl[i],domainType)
    }

    eqApp:=ctx.Equality().Eq(x,y,np,ni,nt)
    eqAppTrigger:=vpr.NewTrigger([]vpr.Exp{eqApp},np,ni,nt)
    // The equality axiom builds fresh x/y applications; it does not
    // consume the earlier getApps used by each injectivity axiom.
    fieldEqs:=make([]vpr.Exp,arity)
    for i,f:=range getFuncs{
        fieldEqs[i]=vpr.NewEqCmp(apply(f,x),apply(f,y),np,ni,nt)
    }
    equalityAxiom:=vpr.NewAnonymousDomainAxiom(
        vpr.NewForall([]*vpr.LocalVarDecl{xDecl,yDecl},[]*vpr.Trigger{eqAppTrigger},
            vpr.NewEqCmp(eqApp,silicon.Ast.BigAnd(fieldEqs),np,ni,nt),np,ni,nt),
        np,ni,domainName,nt)
    injective:=make([]vpr.DomainAxiom,arity)
    for i:=range typeVars{
        // Both the trigger and the reverse application use the exact
        // previously retained getter application, as in the source.
        injective[i]=vpr.NewAnonymousDomainAxiom(
            vpr.NewForall([]*vpr.LocalVarDecl{xDecl},[]*vpr.Trigger{getAppTriggers[i]},
                vpr.NewEqCmp(apply(revFuncs[i],getApps[i]),x,np,ni,nt),np,ni,nt),
            np,ni,domainName,nt)
    }
    axioms:=append([]vpr.DomainAxiom{equalityAxiom},injective...)

	functions := append(append(make([]*vpr.DomainFunc, 0, 2*arity), revFuncs...), getFuncs...)
	domain := vpr.NewDomain(domainName, functions, axioms, typeVars, rt.None[rt.Map[string, string]](), np, ni, nt)

	c.genDomains = &sharedStructDomainCons{head:domain,tail:c.genDomains}
	c.domains[arity] = domain
	for i, f := range getFuncs {
		c.gets[arityIndex{idx: i, arity: arity}] = f
	}
	c.genArities[arity] = struct{}{}
}

// Typ returns type of shared-struct domain.
func (c *SharedStructComponentImpl) Typ(t ComponentParameter, ctx context.Context) vpr.Type {
	arity := len(t)
	if _, ok := c.genArities[arity]; !ok {
		c.genDomain(arity, ctx)
	}
    // Actual source domains(arity).typVars before mapping t, then
    // independently domains(arity) in the final DomainType argument.
    typVars:=c.domains[arity].TypVars()
	types := make([]vpr.Type, arity)
	for i, f := range t {
		types[i] = f.Type
	}
    typeVarMap:=rt.MapOf(rt.Zip(typVars,types)...)
    return vpr.DomainTypeObj.Apply(c.domains[arity],typeVarMap)
}

// Get is the getter of shared-struct domain.
func (c *SharedStructComponentImpl) Get(base vpr.Exp, idx int, t ComponentParameter, src in.Node, ctx context.Context) vpr.Exp {
	arity := len(t)
	if _, ok := c.genArities[arity]; !ok {
		c.genDomain(arity, ctx)
	}
	pos, info, errT := structMeta(src)
    // Actual getter Map.apply before the base type getter.
    getter:=c.gets[arityIndex{idx:idx,arity:arity}]
    args:=[]vpr.Exp{base}
	typVarsMap := base.Typ().(*vpr.DomainType).TypVarsMap()
	return vpr.DomainFuncAppObj.Apply(getter,args,typVarsMap,pos,info,errT)
}
