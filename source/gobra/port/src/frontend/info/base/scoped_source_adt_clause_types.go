// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostTypeTyping.scala63 and Type.scala71–74 actual AdtT constructor.
package base

import(
    ast "gobra-direct/ast/frontend"
    "gobra-direct/viper/rt"
)

type sourceAdtClauseTypesCell struct{_ byte}
type ScopedSourceAdtClauseTypesVector struct{
    identity any
    clauses []*AdtClauseT
}
type sourceAdtClauseTypeOwner struct{
    owner *AdtT
    vector ScopedSourceAdtClauseTypesVector
}

func(v ScopedSourceAdtClauseTypesVector)known()bool{
    if len(v.clauses)==0{return v.identity==ast.SourceCanonicalVector0Reference()}
    id,ok:=v.identity.(*sourceAdtClauseTypesCell)
    if !ok||id==nil{return false}
    for _,clause:=range v.clauses{
        if clause==nil||clause.sourceFields==nil||clause.sourceFields.owner!=clause{return false}
    }
    return true
}

// The actual AST clause Vector.map source call; no native slice adapter.
// Every callback runs once in original order before the fresh AdtT body.
func ScopedSourceMapAdtClauses(v ast.SourceAdtClausesVector,clause func(*ast.PAdtClause)*AdtClauseT)ScopedSourceAdtClauseTypesVector{
    if clause==nil{panic(sourceAdtFieldsUnavailable{})}
    size:=v.Len()
    if size==0{return ScopedSourceAdtClauseTypesVector{identity:ast.SourceCanonicalVector0Reference()}}
    clauses:=make([]*AdtClauseT,size)
    for i,n:=range v.Values(){clauses[i]=clause(n)}
    result:=ScopedSourceAdtClauseTypesVector{identity:&sourceAdtClauseTypesCell{},clauses:clauses}
    if !result.known(){panic(sourceAdtFieldsUnavailable{})}
    return result
}
func NewScopedSourceAdtT(v ScopedSourceAdtClauseTypesVector,decl *ast.PTypeDef,context ContextualTypeContext)*AdtT{
    if !v.known()||decl==nil{panic(sourceAdtFieldsUnavailable{})}
    // Original PrettyType/constructor fields, then eager adtDecl cast
    // and fresh declaredType; source owner bound before return.
    result:=&AdtT{prettyType:newPrettyType(func()string{return decl.Left.Name}),clauses:append([]*AdtClauseT(nil),v.clauses...),decl:decl,context:context}
    result.adtDecl=rt.As[*ast.PAdtType](decl.Right)
    result.declaredType=NewDeclaredT(decl,context)
    result.sourceClauses=&sourceAdtClauseTypeOwner{owner:result,vector:v}
    return result
}
func(t *AdtT)ScopedSourceAdtClausesMarked()bool{return t!=nil&&t.sourceClauses!=nil}
func(t *AdtT)ScopedSourceAdtClausesVector()(ScopedSourceAdtClauseTypesVector,bool){
    if t==nil||t.sourceClauses==nil||t.sourceClauses.owner!=t||!t.sourceClauses.vector.known(){return ScopedSourceAdtClauseTypesVector{},false}
    v:=t.sourceClauses.vector
    if len(t.clauses)!=len(v.clauses){return ScopedSourceAdtClauseTypesVector{},false}
    for i,c:=range t.clauses{if c!=v.clauses[i]{return ScopedSourceAdtClauseTypesVector{},false}}
    return v,true
}


// Actual first-list AdtT clauses Vector.equals, independent from
// semantic type identity. The selected callback is raw Type equality.
func(v ScopedSourceAdtClauseTypesVector)ScopedSourceCaseEquals(other ScopedSourceAdtClauseTypesVector,eq func(*AdtClauseT,*AdtClauseT)bool)(bool,bool){
    if !v.known()||!other.known()||eq==nil{return false,false}
    if v.identity==other.identity{return true,true}
    if len(v.clauses)!=len(other.clauses){return false,true}
    for i,c:=range v.clauses{if !eq(c,other.clauses[i]){return false,true}}
    return true,true
}

func(v ScopedSourceAdtClauseTypesVector)Len()int{
    if !v.known(){panic(sourceAdtFieldsUnavailable{})}
    return len(v.clauses)
}
func(v ScopedSourceAdtClauseTypesVector)At(i int)*AdtClauseT{
    if !v.known(){panic(sourceAdtFieldsUnavailable{})}
    return v.clauses[i]
}
