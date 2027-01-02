// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra Program.scala326–327 and Desugar.scala3980–3996,
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Actual selected source ADT definition vector and nested Field vectors.
package internal

import(
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/reporting"
)
type sourceAdtDefinitionArgsOwner struct{
    self *AdtClause
    vector SourceStructFieldsVector
}
func NewSourceAdtClause(name *AdtClauseProxy,args SourceStructFieldsVector,info reporting.ParserInfo)*AdtClause{
    p:=NewAdtClause(name,args.Values(),info)
    p.sourceArgs=&sourceAdtDefinitionArgsOwner{self:p,vector:args}
    return p
}
func(p *AdtClause)SourceDefinitionArgs()(SourceStructFieldsVector,bool){
    if p==nil||p.sourceArgs==nil||p.sourceArgs.self!=p{return SourceStructFieldsVector{},false}
    v:=p.sourceArgs.vector
    if !v.matchesFields(p.Args){return SourceStructFieldsVector{},false}
    return v,true
}
type sourceAdtDefinitionClauseCell struct{clauses []*AdtClause}
type SourceAdtDefinitionClauseVector struct{identity any;cell *sourceAdtDefinitionClauseCell}
type sourceAdtDefinitionClauseOwner struct{
    self *AdtDefinition
    vector SourceAdtDefinitionClauseVector
}
// Called only on the actual completed clause map source producer.
func NewSourceAdtDefinitionClausesFromMap(clauses []*AdtClause)SourceAdtDefinitionClauseVector{
    if len(clauses)==0{return SourceAdtDefinitionClauseVector{identity:frontend.SourceCanonicalVector0Reference()}}
    for _,p:=range clauses{if _,known:=p.SourceDefinitionArgs();!known{panic(sourceStructFieldsVectorUnavailable{})}}
    cell:=&sourceAdtDefinitionClauseCell{clauses:append([]*AdtClause(nil),clauses...)}
    return SourceAdtDefinitionClauseVector{identity:cell,cell:cell}
}
func(v SourceAdtDefinitionClauseVector)known()bool{
    if v.cell==nil{return v.identity==frontend.SourceCanonicalVector0Reference()}
    if v.identity!=v.cell||len(v.cell.clauses)==0{return false}
    for _,p:=range v.cell.clauses{if _,known:=p.SourceDefinitionArgs();!known{return false}}
    return true
}
func(v SourceAdtDefinitionClauseVector)values()[]*AdtClause{
    if !v.known(){panic(sourceStructFieldsVectorUnavailable{})}
    if v.cell==nil{return nil}
    return append([]*AdtClause(nil),v.cell.clauses...)
}
func NewSourceAdtDefinition(name string,v SourceAdtDefinitionClauseVector,info reporting.ParserInfo)*AdtDefinition{
    p:=NewAdtDefinition(name,v.values(),info)
    p.sourceClauses=&sourceAdtDefinitionClauseOwner{self:p,vector:v}
    return p
}
func(p *AdtDefinition)SourceDefinitionClauses()(SourceAdtDefinitionClauseVector,bool){
    if p==nil||p.sourceClauses==nil||p.sourceClauses.self!=p{return SourceAdtDefinitionClauseVector{},false}
    v:=p.sourceClauses.vector
    if !v.known(){return SourceAdtDefinitionClauseVector{},false}
    fields:=v.values()
    if len(fields)!=len(p.Clauses){return SourceAdtDefinitionClauseVector{},false}
    for i,x:=range fields{if x!=p.Clauses[i]{return SourceAdtDefinitionClauseVector{},false}}
    return v,true
}

// Actual retained clause iteration for source map/flatMap consumers.
func(v SourceAdtDefinitionClauseVector)Each(f func(*AdtClause)){
    if !v.known(){panic(sourceStructFieldsVectorUnavailable{})}
    if v.cell==nil{return}
    for _,c:=range v.cell.clauses{f(c)}
}

func(v SourceAdtDefinitionClauseVector)Len()int{
    if !v.known(){panic(sourceStructFieldsVectorUnavailable{})}
    if v.cell==nil{return 0};return len(v.cell.clauses)
}
func(v SourceAdtDefinitionClauseVector)At(i int)*AdtClause{
    if !v.known(){panic(sourceStructFieldsVectorUnavailable{})}
    if v.cell==nil{var nilValues []*AdtClause;return nilValues[i]}
    return v.cell.clauses[i]
}
// Selected actual mapped clause Vector filter: fitting all-pass retains
// original; BigVector source filter always creates fresh positive builder
// result. Empty result canonical singleton.
func(v SourceAdtDefinitionClauseVector)Filter(f func(*AdtClause)bool)SourceAdtDefinitionClauseVector{
    var out []*AdtClause
    v.Each(func(c *AdtClause){if f(c){out=append(out,c)}})
    if v.Len()<=32&&len(out)==v.Len(){return v}
    return NewSourceAdtDefinitionClausesFromMap(out)
}
