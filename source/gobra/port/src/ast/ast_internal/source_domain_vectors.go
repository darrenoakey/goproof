// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual internal DomainDefinition and DomainFunc first-list vectors.
package internal
import "gobra-direct/reporting"
type SourceDomainDefinitionFields struct{Funcs SourceDesugarResultVector[*DomainFunc];Axioms SourceDesugarResultVector[*DomainAxiom]}
type sourceDomainDefinitionOwner struct{self *DomainDefinition;name string;fields SourceDomainDefinitionFields}
type sourceDomainFuncOwner struct{self *DomainFunc;name *DomainFuncProxy;args SourceDesugarResultVector[*ParameterIn];result *ParameterOut}
func NewSourceDomainDefinition(name string,fields SourceDomainDefinitionFields,info reporting.ParserInfo)*DomainDefinition{
    p:=NewDomainDefinition(name,fields.Funcs.Values(),fields.Axioms.Values(),info)
    p.sourceDomain=&sourceDomainDefinitionOwner{self:p,name:name,fields:fields}
    return p
}
func NewSourceDomainFunc(name *DomainFuncProxy,args SourceDesugarResultVector[*ParameterIn],result *ParameterOut,info reporting.ParserInfo)*DomainFunc{
    p:=NewDomainFunc(name,args.Values(),result,info)
    p.sourceDomainFunc=&sourceDomainFuncOwner{self:p,name:name,args:args,result:result}
    return p
}
func(p *DomainDefinition)ScopedSourceDomainMarked()bool{return p!=nil&&p.sourceDomain!=nil}
func(p *DomainDefinition)ScopedSourceDomainFields()(SourceDomainDefinitionFields,bool){
    var no SourceDomainDefinitionFields
    if !p.ScopedSourceDomainMarked(){return no,false}
    o:=p.sourceDomain;f:=o.fields
    if o.self!=p||o.name!=p.Name||!sourceMemberNodeVectorBound(f.Funcs,p.Funcs)||!sourceMemberNodeVectorBound(f.Axioms,p.Axioms){return no,false}
    return f,true
}
func(p *DomainFunc)ScopedSourceDomainFuncMarked()bool{return p!=nil&&p.sourceDomainFunc!=nil}
func(p *DomainFunc)ScopedSourceDomainArgs()(SourceDesugarResultVector[*ParameterIn],bool){
    var no SourceDesugarResultVector[*ParameterIn]
    if !p.ScopedSourceDomainFuncMarked(){return no,false}
    o:=p.sourceDomainFunc
    if o.self!=p||!sourceWriterNodeRef(o.name,p.Name)||!sourceWriterNodeRef(o.result,p.Results)||!sourceMemberNodeVectorBound(o.args,p.Args){return no,false}
    return o.args,true
}
