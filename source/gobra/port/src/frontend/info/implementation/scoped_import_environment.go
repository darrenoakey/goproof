// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: TypeInfoImpl.scala, NameResolution.scala and MemberResolution.scala
// at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"
	"sync"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// Foreign type checking enters the declaration-owner evaluation through the
// caller's token, not through the legacy public ExternalRegular entry point.
type scopedExternalRegularContext interface {
	ExternalRegularSourceIn(*sourcebase.AttributeScope, ast.PIdnNode) ast.SourceAstOption[st.Regular]
}

type scopedImportEnvironment struct {
	t *TypeInfoImpl
	// One metadata lock on this exact owner, shared by all scoped access
	// producers and readers; never held across lazy/attribute evaluation.
	accessMu sync.Mutex
    sourceExternalAccess sourceExternalAccessVector
	late *sourcebase.ScopedCachedAttribute[*ast.PPackage, env]
	scoped *sourcebase.ScopedCachedAttribute[ast.PNode, env]
	top *sourcebase.ScopedOwnerLazy[env]
	unqualified *sourcebase.ScopedCachedAttribute[*ast.PIdnUse, st.Entity]
}

func newScopedImportEnvironment(t *TypeInfoImpl, monitor *sourcebase.AttributeNode, def sourcebase.ScopedEval[ast.PDefLikeId, st.Entity], sequential sourcebase.ScopedChain[ast.PNode, env]) *scopedImportEnvironment {
	i := &scopedImportEnvironment{t:t,sourceExternalAccess:sourceExternalAccessVector{identity:ast.SourceCanonicalVector0Reference()}}
	// The original lazy tree relations are forced only by this attribute's
	// actual parent/last-child query, never by import-owner construction.
	parent, lastChild := scopedNodeRelation(t.tree.Parent), scopedNodeRelation(t.tree.LastChild)
	i.late = &sourcebase.ScopedCachedAttribute[*ast.PPackage,env]{
		Name:"lateEnvironments", Node:nodeReceiver[*ast.PPackage],
		Compute:func(s *sourcebase.AttributeScope,p *ast.PPackage) env {
			var definitions []ast.PDefLikeId
			for _,m := range p.Declarations().Values() {
				definitions=append(definitions,scopedLatePackageDefinitions(m)...)
			}
			var entities []struct { Name string; Entity st.Entity }
			for _,d := range definitions {
				entities=append(entities,struct { Name string; Entity st.Entity }{serialize(d),def(s,d)})
			}
			return st.SymbolEnvironment.Rootenv(entities...)
		},
	}
	i.scoped = &sourcebase.ScopedCachedAttribute[ast.PNode,env]{
		Name:"scopedDefenv", Node:nodeReceiver[ast.PNode],
		Compute:func(s *sourcebase.AttributeScope,n ast.PNode) env {
			// Kiama lastChild.pair(PScope, c) binds n itself, not n's parent.
			if c:=lastChild.Apply(n);len(c)==1 {
				if _,ok:=n.(ast.PScope);ok {
					return sequential.ApplyIn(s,c[0]) // Chain.apply = Out.
				}
			}
			if p:=parent.Apply(n);len(p)==1 {return i.scoped.ApplyIn(s,p[0])}
			util.Violation(fmt.Sprintf("Only the root has no parent, but got %v",n))
			return nil
		},
	}
	i.top=sourcebase.NewScopedOwnerLazy(monitor,func(s *sourcebase.AttributeScope)env{
		p:=t.tree.OriginalRoot().(*ast.PPackage)
		base:=i.scoped.ApplyIn(s,p)
		late:=i.late.ApplyIn(s,p)
		return append(append(env{},base...),late...)
	})
	i.unqualified=&sourcebase.ScopedCachedAttribute[*ast.PIdnUse,st.Entity]{
		Name:"tryUnqualifiedPackageLookup",Node:nodeReceiver[*ast.PIdnUse],
		Compute:i.computeUnqualified,
	}
	return i
}

func scopedLatePackageDefinitions(m ast.PMember) []ast.PDefLikeId {
	var typ ast.PType
	switch d:=m.(type) {
	case ast.PTypeDecl: typ=d.GetRight()
	case *ast.PExplicitGhostMember: return scopedLatePackageDefinitions(d.Actual)
	default: return nil
	}
	var out []ast.PDefLikeId
	switch d:=typ.(type) {
	case *ast.PDomainType: for _,f:=range d.Funcs.Values() {out=append(out,f.Id)}
	case *ast.PAdtType: for _,c:=range d.Clauses.Values() {out=append(out,c.Id)}
	}
	return out
}

func (i *scopedImportEnvironment) ExternalRegularSourceIn(s *sourcebase.AttributeScope,id ast.PIdnNode)ast.SourceAstOption[st.Regular]{
	r:=st.SymbolEnvironment.Lookup(i.top.ValueIn(s),id.GetName(),func() st.Entity{return st.NewUnknownEntity()},false)
	member,ok:=r.(st.Regular)
	if !ok{return ast.NewSourceAstNone[st.Regular]()}
	return ast.NewSourceAstSome[st.Regular](i.registerExternallyAccessedEntityIn(s,member))
}
func (i *scopedImportEnvironment) ExternalRegularIn(s *sourcebase.AttributeScope,id ast.PIdnNode)(st.Regular,bool){
    o:=i.ExternalRegularSourceIn(s,id)
    if o.IsEmpty(){return nil,false}
    return o.Get(),true
}

func (i *scopedImportEnvironment) PackageLookupIn(s *sourcebase.AttributeScope,target frontend.AbstractImport,id *ast.PIdnUse)scopedLookup[st.Entity]{
	foreign,ok:=i.t.dependentTypeInfo[target]
	if !ok {
		util.Violation(fmt.Sprintf("Expected that package %s has access to the type information of package %s",i.t.tree.Root().(*ast.PPackage).Info.ID(),target))
	}
    raw:=foreign.(scopedExternalRegularContext).ExternalRegularSourceIn(s,id)
    o:=resolution.SourcePackageLookupPair(raw)
    if o.IsEmpty(){return scopedLookup[st.Entity]{source:o,sourceKnown:true}}
    pair:=o.Get()
    return scopedLookup[st.Entity]{member:pair.Member(),path:pair.PathValues(),present:true,source:o,sourceKnown:true}
}

func(i *scopedImportEnvironment) LateEnvironmentsIn(s *sourcebase.AttributeScope,p *ast.PPackage)env{
	return i.late.ApplyIn(s,p)
}

func(i *scopedImportEnvironment) UnqualifiedIn(s *sourcebase.AttributeScope,id *ast.PIdnUse)st.Entity{
	return i.unqualified.ApplyIn(s,id)
}

// The overlay tree is LeaveAlone and native Tree.Parent enforces one parent.
// Walk original AST parent ownership only, and keep per-file import ordering.
func(i *scopedImportEnvironment) computeUnqualified(s *sourcebase.AttributeScope,id *ast.PIdnUse)st.Entity{
	var pkg *ast.PPackage
	var program *ast.PProgram
	for n:=ast.PNode(id);n!=nil;{
		switch p:=n.(type){
		case *ast.PProgram: if program==nil{program=p}
		case *ast.PPackage: pkg=p
		}
		if pkg!=nil{break}
		parents:=i.t.tree.Parent().Apply(n)
		if len(parents)!=1{break}
		n=parents[0]
	}
	if pkg==nil{
		util.Violation(fmt.Sprintf("Expected node %v to have a parent of type PPackage, but none found.",id))
	}
	if pkg.PackageClause.ID.Name=="builtin"{return st.NewUnknownEntity()}
	if b:=i.PackageLookupIn(s,frontend.BuiltInImport{},id);b.present{return b.member}
	if program==nil{return st.NewUnknownEntity()}
	var member st.Entity
	found:=0
	for _,imp:=range program.Imports.Values(){
		if u,ok:=imp.(*ast.PUnqualifiedImport);ok{
			x:=i.PackageLookupIn(s,frontend.RegularImport{ImportPath:u.ImportPath()},id)
			if x.present{member=x.member;found++}
		}
	}
	switch found{
	case 0:return st.NewUnknownEntity()
	case 1:return member
	default:return st.NewMultipleEntity()
	}
}
