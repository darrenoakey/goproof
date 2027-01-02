// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Tuple and Slice library Domain mixed concrete Seq
// families: Tuple funcs/typeVars Vector, axioms List; Slice funcs/
// typeVars List, axioms Vector. Program source scope preserves receiver
// filter and concat law, no arbitrary Seq or physical radix inference.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type SourceDomainSeq[A any]struct{
    list sourcewriterlist.List[A]
    vector sourcewritervec.SourceWriterEffectVector[A]
}
func SourceDomainSeqList[A any](v sourcewriterlist.List[A])SourceDomainSeq[A]{return SourceDomainSeq[A]{list:v}}
func SourceDomainSeqVector[A any](v sourcewritervec.SourceWriterEffectVector[A])SourceDomainSeq[A]{return SourceDomainSeq[A]{vector:v}}
func(v SourceDomainSeq[A])known()bool{return v.list.Known()!=v.vector.Known()}
func(v SourceDomainSeq[A])values()[]A{
    if !v.known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual mixed source Domain Seq"})}
    if v.list.Known(){return v.list.Values()};return v.vector.Values()
}
func(v SourceDomainSeq[A])matches(native []A)bool{
    if !v.known(){return false}
    if v.list.Known(){return sourceProgramListMatches(v.list,native)}
    if v.vector.Len()!=len(native){return false}
    for i,x:=range native{
        a,b:=reflect.ValueOf(v.vector.At(i)),reflect.ValueOf(x)
        if !a.IsValid()||!b.IsValid()||a.Type()!=b.Type()||a.Kind()!=reflect.Pointer||a.IsNil()||b.IsNil()||a.Pointer()!=b.Pointer(){return false}
    }
    return true
}
type ScopedSourceMixedDomainFields struct{
    Functions SourceDomainSeq[*DomainFunc]
    Axioms SourceDomainSeq[DomainAxiom]
    TypVars SourceDomainSeq[*TypeVar]
}
type scopedSourceDomainMixedOwner struct{self *Domain;name string;fields ScopedSourceMixedDomainFields;interpretations sourceoption.Option[*sourceInterpretationMap]}
func(f ScopedSourceMixedDomainFields)known()bool{
    if !f.Functions.known()||!f.Axioms.known()||!f.TypVars.known(){return false}
    // Actual source library shapes and Chopper copy List/List/Vector.
    return (f.Functions.vector.Known()&&f.Axioms.list.Known()&&f.TypVars.vector.Known())||
        (f.Functions.list.Known()&&f.Axioms.vector.Known()&&f.TypVars.list.Known())||
        (f.Functions.list.Known()&&f.Axioms.list.Known()&&f.TypVars.vector.Known()) // actual Chopper copy retains typeVars Vector
}
func NewScopedSourceMixedDomain(name string,f ScopedSourceMixedDomainFields,pos Position,info Info,errT ErrorTrafo)(*Domain,bool){
    if !f.known(){return nil,false}
    interpretations:=sourceoption.None[*sourceInterpretationMap]()
    d:=NewDomain(name,f.Functions.values(),f.Axioms.values(),f.TypVars.values(),rt.None[rt.Map[string,string]](),pos,info,errT)
    d.sourceDomainMixed=&scopedSourceDomainMixedOwner{self:d,name:name,fields:f,interpretations:interpretations}
    _,known:=scopedSourceMixedDomainFields(d);return d,known
}
func ScopedSourceDomainMixedMarked(d *Domain)bool{return d!=nil&&d.sourceDomainMixed!=nil}
func scopedSourceMixedDomainFields(d *Domain)(ScopedSourceMixedDomainFields,bool){
    var no ScopedSourceMixedDomainFields
    if !ScopedSourceDomainMixedMarked(d)||d.Self()!=d||d.sourceDomainLists!=nil||d.sourceParsedDomainSignature!=nil||d.sourceDomainVectors!=nil{return no,false}
    o:=d.sourceDomainMixed;f:=o.fields
    if o.self!=d||o.name!=d.name||!f.known()||!o.interpretations.Known()||!o.interpretations.IsEmpty()||!d.interpretations.IsEmpty()||!f.Functions.matches(d.functions)||!f.Axioms.matches(d.axioms)||!f.TypVars.matches(d.typVars){return no,false}
    return f,true
}
func sourceMixedDomainAxiomKnown(a DomainAxiom)bool{
    switch x:=a.(type){
    case *NamedDomainAxiom:return x!=nil&&x.Self()==x
    case *AnonymousDomainAxiom:return x!=nil&&x.Self()==x
    default:return false
    }
}
func sourceProgramDomainMixedDeclarations(d *Domain)(sourcewriterlist.List[Declaration],sourcewritervec.SourceWriterEffectVector[Declaration],bool){
    var noList sourcewriterlist.List[Declaration]
    var noVector sourcewritervec.SourceWriterEffectVector[Declaration]
    f,known:=scopedSourceMixedDomainFields(d);if !known{return noList,noVector,false}
    if f.Axioms.list.Known(){
        f.Axioms.list.Each(func(a DomainAxiom){if !sourceMixedDomainAxiomKnown(a){known=false}})
        if !known{return noList,noVector,false}
        filtered:=sourcewriterlist.Filter(f.Axioms.list,func(a DomainAxiom)bool{_,ok:=a.(*NamedDomainAxiom);return ok})
        named,known:=sourcewriterlist.NarrowView[DomainAxiom,*NamedDomainAxiom](filtered);if !known{return noList,noVector,false}
        decls,known:=sourcewriterlist.CovariantView[*NamedDomainAxiom,Declaration](named);if !known{return noList,noVector,false}
        if f.Functions.list.Known(){funcs,known:=sourcewriterlist.CovariantView[*DomainFunc,Declaration](f.Functions.list);if !known{return noList,noVector,false};return sourcewriterlist.Concat(decls,funcs),noVector,true}
        funcs,known:=sourcewritervec.CovariantView[*DomainFunc,Declaration](f.Functions.vector);if !known{return noList,noVector,false}
        return sourcewriterlist.AppendVector(decls,funcs),noVector,true
    }
    // Actual Slice axiom Vector.filter: full ordered predicate demand.
    // Fitting all-pass retains receiver; positive BigVector filter has
    // fresh result; empty always canonical. Exact mapped producer only.
    a:=f.Axioms.vector
    var selected []DomainAxiom
    for i:=0;i<a.Len();i++{
        x:=a.At(i);if !sourceMixedDomainAxiomKnown(x){return noList,noVector,false}
        if _,ok:=x.(*NamedDomainAxiom);ok{selected=append(selected,x)}
    }
    filtered:=a
    if a.Len()>32||len(selected)!=a.Len(){filtered,known=sourcewritervec.BuildFrom(a,selected);if !known{return noList,noVector,false}}
    named,known:=sourcewritervec.NarrowView[DomainAxiom,*NamedDomainAxiom](filtered);if !known{return noList,noVector,false}
    decls,known:=sourcewritervec.CovariantView[*NamedDomainAxiom,Declaration](named);if !known{return noList,noVector,false}
    funcs,known:=sourcewriterlist.CovariantView[*DomainFunc,Declaration](f.Functions.list);if !known{return noList,noVector,false}
    // Actual Vector++List. Nil known-size zero retains receiver;
    // positive List unknown-size strict vector builder fresh outer.
    if funcs.IsEmpty(){return noList,decls,true}
    result,known:=sourcewritervec.BuildFrom(decls,append(decls.Values(),funcs.Values()...))
    return noList,result,known
}
