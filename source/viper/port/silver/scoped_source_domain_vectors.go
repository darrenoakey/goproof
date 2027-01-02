// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Silver Domain function/axiom Vector producer, default
// typevar Nil and interpretations None, selected Program scope callback.
package silver
import(
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type ScopedSourceDomainVectorFields struct{
    Functions sourcewritervec.SourceWriterEffectVector[*DomainFunc]
    Axioms sourcewritervec.SourceWriterEffectVector[DomainAxiom]
}
type scopedSourceDomainVectorOwner struct{
    self *Domain
    name string
    fields ScopedSourceDomainVectorFields
    typVars sourcewriterlist.List[*TypeVar]
    interpretations sourceoption.Option[*sourceInterpretationMap]
}
func NewScopedSourceVectorDomain(name string,f ScopedSourceDomainVectorFields,pos Position,info Info,errT ErrorTrafo)(*Domain,bool){
    if !f.Functions.Known()||!f.Axioms.Known(){return nil,false}
    typVars:=sourcewriterlist.Nil[*TypeVar]()
    interpretations:=sourceoption.None[*sourceInterpretationMap]()
    d:=NewDomain(name,f.Functions.Values(),f.Axioms.Values(),typVars.Values(),rt.None[rt.Map[string,string]](),pos,info,errT)
    d.sourceDomainVectors=&scopedSourceDomainVectorOwner{self:d,name:name,fields:f,typVars:typVars,interpretations:interpretations}
    _,known:=ScopedSourceDomainVectorFieldsOf(d);return d,known
}
func ScopedSourceDomainVectorMarked(d *Domain)bool{return d!=nil&&d.sourceDomainVectors!=nil}
func ScopedSourceDomainVectorFieldsOf(d *Domain)(ScopedSourceDomainVectorFields,bool){
    var no ScopedSourceDomainVectorFields
    if !ScopedSourceDomainVectorMarked(d)||d.Self()!=d||d.sourceDomainLists!=nil||d.sourceDomainMixed!=nil||d.sourceParsedDomainSignature!=nil{return no,false}
    o:=d.sourceDomainVectors;f:=o.fields
    if o.self!=d||o.name!=d.name||!f.Functions.Known()||!f.Axioms.Known()||!o.typVars.Known()||!o.typVars.IsEmpty()||len(d.typVars)!=0||!o.interpretations.Known()||!o.interpretations.IsEmpty()||!d.interpretations.IsEmpty()||len(d.functions)!=f.Functions.Len()||len(d.axioms)!=f.Axioms.Len(){return no,false}
    for i,x:=range d.functions{if x==nil||f.Functions.At(i)!=x{return no,false}}
    for i,x:=range d.axioms{if x==nil||f.Axioms.At(i)!=x{return no,false}}
    return f,true
}
// Actual Program.scala35 domain filter then concat. Selected source
// DomainEncoding produces only AnonymousDomainAxiom. Named/other cases
// need an exact retained filtered Vector/cast law, not native promotion.
func sourceProgramDomainDeclarations(d *Domain)(sourcewritervec.SourceWriterEffectVector[Declaration],bool){
    var no sourcewritervec.SourceWriterEffectVector[Declaration]
    f,known:=ScopedSourceDomainVectorFieldsOf(d);if !known{return no,false}
    for i:=0;i<f.Axioms.Len();i++{
        switch a:=f.Axioms.At(i).(type){
        case *AnonymousDomainAxiom:if a==nil{return no,false}
        default:return no,false
        }
    }
    // Original filter all false: canonical Vector0 including genuine
    // empty receiver. Cast of empty Seq and covariance preserve singleton.
    filtered,known:=sourcewritervec.BuildFrom(f.Axioms,[]Declaration(nil));if !known{return no,false}
    funcs,known:=sourcewritervec.CovariantView[*DomainFunc,Declaration](f.Functions);if !known{return no,false}
    return sourcewritervec.Concat(filtered,funcs)
}
