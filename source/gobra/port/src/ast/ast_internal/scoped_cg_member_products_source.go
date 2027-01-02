// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:132–329. All sealed Member outer products.
// The actual nested source product domains remain bounded; no general
// reflection or rendered hash fallback, and no Seq.diff activation.
package internal

import(
    "gobra-direct/util"
    frontend "gobra-direct/ast/frontend"
)

type scopedCGMemberProduct struct {
    tag string
    fields []any
    kind uint8 // 1 Method/PureMethod, 2 BuiltIn, 3 other exact Member
}

func scopedCGMemberShape(m Member)(scopedCGMemberProduct,bool){
    if tag,_,ok:=scopedCGMethodShape(m);ok{return scopedCGMemberProduct{tag:tag,kind:1},true}
    if b,ok:=m.(BuiltInMember);ok{
        if p,known:=builtinProduct(b);known{return scopedCGMemberProduct{tag:p.prefix,kind:2},true}
        return scopedCGMemberProduct{},false
    }
    switch x:=m.(type){
    case *GlobalVarDecl:
        if x!=nil{
            if x.ScopedSourceGlobalVarMarked(){
                f,known:=x.ScopedSourceGlobalVarFields();if !known{return scopedCGMemberProduct{},false}
                return scopedCGMemberProduct{tag:"GlobalVarDecl",fields:[]any{f.Left,f.Statements},kind:3},true
            }
            return scopedCGMemberProduct{tag:"GlobalVarDecl",fields:[]any{x.Left,x.DeclStmts},kind:3},true
        }
    case *GlobalConstDecl:
        if x!=nil{return scopedCGMemberProduct{tag:"GlobalConstDecl",fields:[]any{x.Left,x.Right},kind:3},true}
    case *MethodSubtypeProof:
        if x!=nil{return scopedCGMemberProduct{tag:"MethodSubtypeProof",fields:[]any{x.SubProxy,x.SuperT,x.SuperProxy,x.Receiver,x.Args,x.Results,x.Body},kind:3},true}
    case *PureMethodSubtypeProof:
        if x!=nil{return scopedCGMemberProduct{tag:"PureMethodSubtypeProof",fields:[]any{x.SubProxy,x.SuperT,x.SuperProxy,x.Receiver,x.Args,x.Results,x.Body},kind:3},true}
    case *Function:
        if x!=nil{
            if x.ScopedSourceImpureMarked(){
                f,known:=x.ScopedSourceImpureFields();if !known{return scopedCGMemberProduct{},false}
                return scopedCGMemberProduct{tag:"Function",fields:[]any{x.Name,f.Args,f.Results,f.Pres,f.Posts,f.Termination,f.Annotations,f.Body},kind:3},true
            }
            return scopedCGMemberProduct{tag:"Function",fields:[]any{x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body},kind:3},true
        }
    case *PureFunction:
        if x!=nil{
            if x.ScopedSourcePureMarked(){
                f,known:=x.ScopedSourcePureFields();if !known{return scopedCGMemberProduct{},false}
                return scopedCGMemberProduct{tag:"PureFunction",fields:[]any{x.Name,f.Args,f.Results,f.Pres,f.Posts,f.Termination,f.Annotations,f.Body,x.IsOpaque},kind:3},true
            }
            return scopedCGMemberProduct{tag:"PureFunction",fields:[]any{x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,x.IsOpaque},kind:3},true
        }
    case *FPredicate:
        if x!=nil{
            if x.ScopedSourcePredicateMemberMarked(){
                f,known:=x.ScopedSourcePredicateMemberFields();if !known{return scopedCGMemberProduct{},false}
                return scopedCGMemberProduct{tag:"FPredicate",fields:[]any{x.Name,f.Args,f.Body},kind:3},true
            }
            return scopedCGMemberProduct{tag:"FPredicate",fields:[]any{x.Name,x.Args,x.Body},kind:3},true
        }
    case *MPredicate:
        if x!=nil{
            if x.ScopedSourcePredicateMemberMarked(){
                f,known:=x.ScopedSourcePredicateMemberFields();if !known{return scopedCGMemberProduct{},false}
                return scopedCGMemberProduct{tag:"MPredicate",fields:[]any{x.Receiver,x.Name,f.Args,f.Body},kind:3},true
            }
            return scopedCGMemberProduct{tag:"MPredicate",fields:[]any{x.Receiver,x.Name,x.Args,x.Body},kind:3},true
        }
    case *DomainDefinition:
        if x!=nil{
            if x.ScopedSourceDomainMarked(){f,known:=x.ScopedSourceDomainFields();if !known{return scopedCGMemberProduct{},false};return scopedCGMemberProduct{tag:"DomainDefinition",fields:[]any{x.Name,f.Funcs,f.Axioms},kind:3},true}
            return scopedCGMemberProduct{tag:"DomainDefinition",fields:[]any{x.Name,x.Funcs,x.Axioms},kind:3},true
        }
    case *AdtDefinition:
        if x!=nil{
            if x.sourceClauses!=nil{
                v,known:=x.SourceDefinitionClauses();if !known{return scopedCGMemberProduct{},false}
                return scopedCGMemberProduct{tag:"AdtDefinition",fields:[]any{x.Name,v},kind:3},true
            }
            return scopedCGMemberProduct{tag:"AdtDefinition",fields:[]any{x.Name,x.Clauses},kind:3},true
        }
    }
    return scopedCGMemberProduct{},false
}

func ScopedCGMemberEqual(a,b Member)(bool,bool){
    l,lk:=scopedCGMemberShape(a);r,rk:=scopedCGMemberShape(b)
    if !lk||!rk{return false,false}
    if a==b{return true,true}
    if l.kind!=r.kind||l.tag!=r.tag{return false,true}
    switch l.kind{
    case 1:return ScopedCGMethodEqual(a,b)
    case 2:return ScopedSourceBuiltinMemberEqual(a.(BuiltInMember),b.(BuiltInMember))
    }
    switch x:=a.(type){
    case *FPredicate:if x.ScopedSourcePredicateMemberMarked()!=b.(*FPredicate).ScopedSourcePredicateMemberMarked(){return false,false}
    case *MPredicate:if x.ScopedSourcePredicateMemberMarked()!=b.(*MPredicate).ScopedSourcePredicateMemberMarked(){return false,false}
    }
    end:=len(l.fields)
    if l.tag=="PureFunction"{
        if a.(*PureFunction).ScopedSourcePureMarked()!=b.(*PureFunction).ScopedSourcePureMarked(){return false,false}
        // Generated Scala equals checks primitive isOpaque before the
        // reference fields; hash still uses declaration order.
        if l.fields[8].(bool)!=r.fields[8].(bool){return false,true}
        end=8
    }
    for i,v:=range l.fields[:end]{
        same,known:=scopedCGMemberFieldEqual(v,r.fields[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func ScopedCGMemberSame(a,b Member)(bool,bool){
    if _,ok:=scopedCGMemberShape(a);!ok{return false,false}
    if _,ok:=scopedCGMemberShape(b);!ok{return false,false}
    return a==b,true
}

func ScopedCGMemberHash(m Member)(uint32,bool){
    p,ok:=scopedCGMemberShape(m)
    if !ok{return 0,false}
    switch p.kind{
    case 1:return ScopedCGMethodHash(m)
    case 2:return ScopedSourceBuiltinMemberHash(m.(BuiltInMember))
    }
    hashes:=make([]uint32,0,len(p.fields))
    for _,f:=range p.fields{
        h,known:=scopedCGMemberFieldHash(f)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(p.tag,hashes...)
}

// Exact nested declaration products; Field uses the shared source field
// law (primitive ghost first for equality, declaration order for hash).
func scopedCGMemberChildShape(n Node)(string,[]any,bool){
    switch x:=n.(type){
    case *DomainFunc:
        if x!=nil{
            if x.ScopedSourceDomainFuncMarked(){a,known:=x.ScopedSourceDomainArgs();if !known{return "",nil,false};return "DomainFunc",[]any{x.Name,a,x.Results},true}
            return "DomainFunc",[]any{x.Name,x.Args,x.Results},true
        }
    case *DomainAxiom:
        if x!=nil{return "DomainAxiom",[]any{x.Expr},true}
    case *AdtClause:
        if x!=nil{
            if x.sourceArgs!=nil{v,known:=x.SourceDefinitionArgs();if !known{return "",nil,false};return "AdtClause",[]any{x.Name,v},true}
            return "AdtClause",[]any{x.Name,x.Args},true
        }
    }
    return "",nil,false
}

func scopedCGMemberChildEqual(a,b Node)(bool,bool){
    l,x,lk:=scopedCGMemberChildShape(a);r,y,rk:=scopedCGMemberChildShape(b)
    if !lk||!rk{return false,false}
    if a==b{return true,true}
    if l!=r{return false,true}
    for i,v:=range x{
        same,known:=scopedCGMemberFieldEqual(v,y[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func scopedCGMemberChildHash(n Node)(uint32,bool){
    tag,fields,ok:=scopedCGMemberChildShape(n)
    if !ok{return 0,false}
    hashes:=make([]uint32,0,len(fields))
    for _,v:=range fields{
        h,known:=scopedCGMemberFieldHash(v)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(tag,hashes...)
}

func scopedCGMemberChildVectorEqual[T Node](a,b []T)(bool,bool){
    if len(a)!=len(b){return false,true}
    for i,v:=range a{
        same,known:=scopedCGMemberChildEqual(v,b[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func scopedCGMemberChildVectorHash[T Node](v []T)(uint32,bool){
    hashes:=make([]uint32,0,len(v))
    for _,n:=range v{
        h,ok:=scopedCGMemberChildHash(n)
        if !ok{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}

func scopedCGAssertionOptionEqual(a,b AssertionOpt)(bool,bool){
    if a.Defined!=b.Defined{return false,true}
    if !a.Defined{return true,true}
    return ScopedCGNodeEqual(a.Value,b.Value)
}
func scopedCGAssertionOptionHash(a AssertionOpt)(uint32,bool){
    if !a.Defined{return util.ScalaCaseClassValueHash("None")}
    h,ok:=ScopedCGNodeHash(a.Value)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}

func scopedCGBlockOptionEqual(a,b *Block)(bool,bool){
    if a==nil||b==nil{return a==b,true}
    return ScopedCGNodeEqual(a,b)
}
func scopedCGBlockOptionHash(a *Block)(uint32,bool){
    if a==nil{return util.ScalaCaseClassValueHash("None")}
    h,ok:=ScopedCGNodeHash(a)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}

func scopedCGMemberFieldEqual(a,b any)(bool,bool){
    switch x:=a.(type){
    case *Block:
        y,ok:=b.(*Block);if !ok{return false,true}
        return scopedCGBlockOptionEqual(x,y)
    case frontend.SourceAstOption[Assertion]:
        y,ok:=b.(frontend.SourceAstOption[Assertion]);if !ok{return false,false}
        return sourcePredicateBodyEqual(x,y)
    case AssertionOpt:
        y,ok:=b.(AssertionOpt);if !ok{return false,true}
        return scopedCGAssertionOptionEqual(x,y)
    case SourceDesugarResultVector[*GlobalVar]:
        y,ok:=b.(SourceDesugarResultVector[*GlobalVar]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*GlobalVar:
        if _,marked:=b.(SourceDesugarResultVector[*GlobalVar]);marked{return false,false}
        y,ok:=b.([]*GlobalVar);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[Stmt]:
        y,ok:=b.(SourceDesugarResultVector[Stmt]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []Stmt:
        if _,marked:=b.(SourceDesugarResultVector[Stmt]);marked{return false,false}
        y,ok:=b.([]Stmt);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[*DomainFunc]:
        y,ok:=b.(SourceDesugarResultVector[*DomainFunc]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*DomainFunc:
        if _,marked:=b.(SourceDesugarResultVector[*DomainFunc]);marked{return false,false}
        y,ok:=b.([]*DomainFunc);if !ok{return false,true}
        return scopedCGMemberChildVectorEqual(x,y)
    case SourceDesugarResultVector[*DomainAxiom]:
        y,ok:=b.(SourceDesugarResultVector[*DomainAxiom]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*DomainAxiom:
        if _,marked:=b.(SourceDesugarResultVector[*DomainAxiom]);marked{return false,false}
        y,ok:=b.([]*DomainAxiom);if !ok{return false,true}
        return scopedCGMemberChildVectorEqual(x,y)
    case SourceAdtDefinitionClauseVector:
        y,ok:=b.(SourceAdtDefinitionClauseVector);if !ok{return false,false}
        if !x.known()||!y.known(){return false,false}
        if x.identity==y.identity{return true,true}
        return scopedCGMemberChildVectorEqual(x.values(),y.values())
    case []*AdtClause:
        if _,marked:=b.(SourceAdtDefinitionClauseVector);marked{return false,false}
        y,ok:=b.([]*AdtClause);if !ok{return false,true}
        return scopedCGMemberChildVectorEqual(x,y)
    case SourceStructFieldsVector:
        y,ok:=b.(SourceStructFieldsVector);if !ok{return false,false}
        return SourceStructFieldsVectorEqual(x,y)
    case []*Field:
        if _,marked:=b.(SourceStructFieldsVector);marked{return false,false}
        return scopedSourceTypeComponentEqual(a,b)
    case string,Type:
        return scopedSourceTypeComponentEqual(a,b)
    default:
        // Shared exact function/method fields only: Proxy, Parameter,
        // Literal, argument/result/spec vectors, MethodBody/Expr options.
        return scopedCGMethodFieldEqual(a,b)
    }
}

func scopedCGMemberFieldHash(v any)(uint32,bool){
    switch x:=v.(type){
    case *Block:return scopedCGBlockOptionHash(x)
    case frontend.SourceAstOption[Assertion]:return sourcePredicateBodyHash(x)
    case AssertionOpt:return scopedCGAssertionOptionHash(x)
    case SourceDesugarResultVector[*GlobalVar]:return sourceWriterNodeVectorHash(x)
    case []*GlobalVar:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[Stmt]:return sourceWriterNodeVectorHash(x)
    case []Stmt:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*DomainFunc]:return sourceWriterNodeVectorHash(x)
    case []*DomainFunc:return scopedCGMemberChildVectorHash(x)
    case SourceDesugarResultVector[*DomainAxiom]:return sourceWriterNodeVectorHash(x)
    case []*DomainAxiom:return scopedCGMemberChildVectorHash(x)
    case SourceAdtDefinitionClauseVector:
        if !x.known(){return 0,false};return scopedCGMemberChildVectorHash(x.values())
    case []*AdtClause:return scopedCGMemberChildVectorHash(x)
    case SourceStructFieldsVector:return SourceStructFieldsVectorHash(x)
    case []*Field,string,Type:return scopedSourceTypeComponentHash(v)
    default:return scopedCGMethodFieldHash(v)
    }
}
