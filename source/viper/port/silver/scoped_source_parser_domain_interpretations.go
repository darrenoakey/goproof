// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// FastParser.scala918–919 / ParseAst.scala1709–1712 actual domain
// interpretation retained group and strict List.map then Map builder.
package silver
import("unicode/utf8";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourcePDomainInterpretationsOwner struct{
    self *PDomainInterpretations
    keyword *PReserved
    group *PGrouped[*PDelimited[*PDomainInterpretation,*PReserved]]
}
type sourceInterpretationBinding struct{key,value string}
type sourceInterpretationMap struct{
    self *sourceInterpretationMap
    source scalachamp.Map[string,string]
    native rt.Map[string,string]
    empty *scopedSourceDomainMap0Cell
}
var sourceInterpretationMapOps=func()*scalachamp.MapOps[string,string]{
    keys,k:=sourceDeclarationMapKeys();if !k{return nil}
    // No source String reference identity is inferred. Actual literal
    // map builders don't demand sameValue even on duplicate keys.
    ops,k:=scalachamp.NewMapOps(keys,func(a,b string)(bool,bool){return false,false});if !k{return nil};return ops
}()
func sourceInterpretationMapKnown(m *sourceInterpretationMap)bool{
    if m==nil||m.self!=m||!m.source.Valid()||m.source.Len()!=m.native.Len(){return false}
    if m.source.Len()==0{if m.empty!=scopedSourceDomainMap0{return false}}else if m.empty!=nil{return false}
    return true
}
func sourceInterpretationMapBuild(pairs sourcewriterlist.List[*sourceInterpretationBinding])(*sourceInterpretationMap,bool){
    if !pairs.Known(){return nil,false}
    b,k:=scalachamp.NewMapBuilder(sourceInterpretationMapOps,scalachamp.SmallMapFactory);if !k{return nil,false}
    if !sourcewriterlist.Forall(pairs,func(p *sourceInterpretationBinding)bool{return p!=nil&&utf8.ValidString(p.key)&&utf8.ValidString(p.value)&&b.Add(p.key,p.value)}){return nil,false}
    return sourceInterpretationMapResult(b.Result())
}
func sourceInterpretationMapResult(m scalachamp.Map[string,string])(*sourceInterpretationMap,bool){
    if !m.Valid()||m.Len()==0&&m.Factory()!=scalachamp.SmallMapFactory{return nil,false}
    raw:=rt.EmptyMap[string,string]()
    m.Each(func(p scalachamp.MapEntry[string,string])bool{raw=raw.Updated(p.Key,p.Value);return true})
    o:=&sourceInterpretationMap{source:m,native:raw}
    o.self=o;if m.Len()==0{o.empty=scopedSourceDomainMap0}
    return o,sourceInterpretationMapKnown(o)
}
func sourcePDomainInterpretationsFields(x *PDomainInterpretations)(*sourcePDomainInterpretationsOwner,bool){
    if !sourcePNodeOwned(x)||x.sourceInterpretations==nil{return nil,false}
    o:=x.sourceInterpretations
    if o.self!=x||o.keyword!=x.k||o.group!=x.m||!sourcePNodeOwned(o.keyword)||o.keyword.Rs()!=Interpretation||!sourcePNodeOwned(o.group){return nil,false}
    if _,k:=sourcePDelimitedFields(o.group.Inner());!k{return nil,false}
    return o,true
}
func sourceNewPDomainInterpretations(k *PReserved,g *PGrouped[*PDelimited[*PDomainInterpretation,*PReserved]],pos Pos)*PDomainInterpretations{
    x:=NewPDomainInterpretations(k,g,pos)
    x.sourceInterpretations=&sourcePDomainInterpretationsOwner{x,k,g}
    if _,known:=sourcePDomainInterpretationsFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainInterpretations owner"})}
    return x
}
func sourcePDomainInterpretationMap(x *PDomainInterpretations)(*sourceInterpretationMap,bool){
    o,k:=sourcePDomainInterpretationsFields(x);if !k{return nil,false}
    list,k:=sourcePDelimitedToSeq(o.group.Inner());if !k{return nil,false}
    // Original entire strict list of actual tuple values before toMap.
    pairs,k:=sourcewriterlist.MapQualified(list,func(v *PDomainInterpretation)(*sourceInterpretationBinding,bool){
        if !sourcePNodeOwned(v)||!sourcePNodeOwned(v.Name())||!sourcePNodeOwned(v.Lit())||!sourcePNodeOwned(v.C())||v.C().Rs()!=Colon{return nil,false}
        name:=v.Name().Str()
        if !sourcePNodeOwned(v.Lit().Grouped())||!sourcePNodeOwned(v.Lit().Grouped().Inner()){return nil,false}
        text:=v.Lit().Str()
        return &sourceInterpretationBinding{name,text},true
    });if !k{return nil,false}
    return sourceInterpretationMapBuild(pairs)
}
