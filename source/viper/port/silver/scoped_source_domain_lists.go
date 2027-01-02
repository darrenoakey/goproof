// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected library Domain Seq(List) fields and interpretation None;
// Program.scala34–35 named axiom filter/cast and function concat.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewritervec"
)
type ScopedSourceDomainListFields struct{
    Functions sourcewriterlist.List[*DomainFunc]
    Axioms sourcewriterlist.List[DomainAxiom]
    TypVars sourcewriterlist.List[*TypeVar]
}
type scopedSourceDomainListOwner struct{self *Domain;name string;fields ScopedSourceDomainListFields;interpretations sourceoption.Option[*sourceInterpretationMap]}
func NewScopedSourceListDomain(name string,f ScopedSourceDomainListFields,pos Position,info Info,errT ErrorTrafo)(*Domain,bool){
    return sourceNewListDomainWithInterpretation(name,f,sourceoption.None[*sourceInterpretationMap](),pos,info,errT)
}
func sourceNewListDomainWithInterpretation(name string,f ScopedSourceDomainListFields,interpretation sourceoption.Option[*sourceInterpretationMap],pos Position,info Info,errT ErrorTrafo)(*Domain,bool){
    if !f.Functions.Known()||!f.Axioms.Known()||!f.TypVars.Known(){return nil,false}
    native,k:=sourceInterpretationOptionNative(interpretation);if !k{return nil,false}
    d:=NewDomain(name,f.Functions.Values(),f.Axioms.Values(),f.TypVars.Values(),native,pos,info,errT)
    d.sourceDomainLists=&scopedSourceDomainListOwner{self:d,name:name,fields:f,interpretations:interpretation}
    _,known:=ScopedSourceDomainListFieldsOf(d);return d,known
}
func ScopedSourceDomainListMarked(d *Domain)bool{return d!=nil&&d.sourceDomainLists!=nil}
func ScopedSourceDomainListFieldsOf(d *Domain)(ScopedSourceDomainListFields,bool){
    var no ScopedSourceDomainListFields
    if !ScopedSourceDomainListMarked(d)||d.Self()!=d||d.sourceDomainVectors!=nil||d.sourceDomainMixed!=nil||d.sourceParsedDomainSignature!=nil{return no,false}
    o:=d.sourceDomainLists;f:=o.fields
    if o.self!=d||o.name!=d.name||!sourceInterpretationOptionMatches(d.interpretations,o.interpretations)||!sourceProgramListMatches(f.Functions,d.functions)||!sourceProgramListMatches(f.Axioms,d.axioms)||!sourceProgramListMatches(f.TypVars,d.typVars){return no,false}
    return f,true
}
func sourceProgramDomainListDeclarations(d *Domain)(sourcewriterlist.List[Declaration],bool){
    var no sourcewriterlist.List[Declaration]
    f,known:=ScopedSourceDomainListFieldsOf(d);if !known{return no,false}
    // Original sealed DomainAxiom predicate exact two concrete classes;
    // source List.filter retains final suffix and all-pass identity.
    f.Axioms.Each(func(x DomainAxiom){
        switch a:=x.(type){
        case *NamedDomainAxiom:if a==nil||a.Self()!=a{known=false}
        case *AnonymousDomainAxiom:if a==nil||a.Self()!=a{known=false}
        default:known=false
        }
    })
    if !known{return no,false}
    selected:=sourcewriterlist.Filter(f.Axioms,func(a DomainAxiom)bool{_,ok:=a.(*NamedDomainAxiom);return ok})
    named,known:=sourcewriterlist.NarrowView[DomainAxiom,*NamedDomainAxiom](selected);if !known{return no,false}
    decls,known:=sourcewriterlist.CovariantView[*NamedDomainAxiom,Declaration](named);if !known{return no,false}
    funcs,known:=sourcewriterlist.CovariantView[*DomainFunc,Declaration](f.Functions);if !known{return no,false}
    return sourcewriterlist.Concat(decls,funcs),true
}
func sourceProgramDomainDeclSeq(d *Domain)(sourcewriterlist.List[Declaration],sourcewritervec.SourceWriterEffectVector[Declaration],bool){
    var noList sourcewriterlist.List[Declaration]
    var noVector sourcewritervec.SourceWriterEffectVector[Declaration]
    if ScopedSourceDomainListMarked(d){ds,known:=sourceProgramDomainListDeclarations(d);return ds,noVector,known}
    if ScopedSourceDomainMixedMarked(d){return sourceProgramDomainMixedDeclarations(d)}
    ds,known:=sourceProgramDomainDeclarations(d);return noList,ds,known
}
