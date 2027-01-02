// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala361–380,723–725/829–836 actual selected positive
// immutable source substitution Map builder and constructor guards.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceParserSubBinding struct{key string;value PType}
type sourceParserSubMap struct{
    self *sourceParserSubMap
    source scalachamp.Map[string,PType]
}
type sourcePositiveTypeSubstitutionOwner struct{
    self PTypeSubstitution
    base *PTypeSubstitutionBase
    mapping *sourceParserSubMap
    native rt.Map[string,PType]
    generalise bool
}
type sourceParserSubValues struct{mapping *sourceParserSubMap}
var sourceParserSubMapOps=func()*scalachamp.MapOps[string,PType]{
    keys,known:=sourceDeclarationMapKeys();if !known{return nil}
    ops,known:=scalachamp.NewMapOps(keys,func(a,b PType)(bool,bool){
        if !sourceParserSubLeafKnown(a)||!sourceParserSubLeafKnown(b){return false,false}
        return a==b,true
    });if !known{return nil}
    return ops
}()
func sourceParserSubLeafKnown(t PType)bool{
    return sourceParserSubLeafKnownActive(t,make(map[PType]bool))
}
func sourceParserSubLeafValid(t PType)(bool,bool){
    if !sourceParserSubLeafKnown(t){return false,false}
    if _,ok:=sourceParserCollectionClass(t);ok{return sourceParserCollectionForall(t,sourceParserSubLeafValid)}
    if d,ok:=t.(*PDomainType);ok{return sourceParserPopulatedDomainValid(d)}
    return sourceParserSimpleTypeValid(t)
}
func sourceParserSubMapKnown(m *sourceParserSubMap)bool{
    if m==nil||m.self!=m||!m.source.Valid(){return false}
    return m.source.Each(func(p scalachamp.MapEntry[string,PType])bool{
        return utf8.ValidString(p.Key)&&sourceParserSubLeafKnown(p.Value)
    })
}
func sourceNewParserSubMap(entries sourcewriterlist.List[*sourceParserSubBinding])(*sourceParserSubMap,bool){
    if !entries.Known(){return nil,false}
    builder,known:=scalachamp.NewMapBuilder(sourceParserSubMapOps,scalachamp.SmallMapFactory);if !known{return nil,false}
    if !sourcewriterlist.Forall(entries,func(p *sourceParserSubBinding)bool{
        return p!=nil&&utf8.ValidString(p.key)&&sourceParserSubLeafKnown(p.value)&&builder.Add(p.key,p.value)
    }){return nil,false}
    m:=&sourceParserSubMap{source:builder.Result()};m.self=m
    return m,sourceParserSubMapKnown(m)
}
func sourcePositiveTypeSubstitutionFields(x *PTypeSubstitutionBase)(*sourcePositiveTypeSubstitutionOwner,bool){
    if x==nil||x.sourcePositiveSubstitution==nil||x.sourceEmptySubstitution!=nil{return nil,false}
    o:=x.sourcePositiveSubstitution
    actual,known:=sourceParserSubstitutionBaseOf(o.self)
    if !known||actual!=x||o.base!=x||x.Self()!=o.self||x.canGeneralise!=o.generalise||x.m!=o.native||
        !sourceParserSubMapKnown(o.mapping)||o.mapping.source.Len()==0{return nil,false}
    return o,true
}
func sourceParserSubMapGet(m *sourceParserSubMap,key string)(sourceoption.Option[PType],bool){
    no:=sourceoption.None[PType]()
    if !sourceParserSubMapKnown(m){return no,false}
    value,found,known:=m.source.Get(key);if !known{return no,false}
    if !found{return no,true}
    return sourceoption.Some(value),true
}
func sourcePositiveTypeSubstitutionGet(x *PTypeSubstitutionBase,key string)(sourceoption.Option[PType],bool){
    o,known:=sourcePositiveTypeSubstitutionFields(x);if !known{return sourceoption.None[PType](),false}
    return sourceParserSubMapGet(o.mapping,key)
}
func sourceParserSubLeafExistsFree(t PType,p func(string)(bool,bool))(bool,bool){
    if !sourceParserSubLeafKnown(t){return false,false}
    if _,ok:=sourceParserCollectionClass(t);ok{return sourceParserCollectionExistsFree(t,p,sourceParserSubLeafExistsFree)}
    if d,ok:=t.(*PDomainType);ok{return sourceParserPopulatedDomainExistsFree(d,p)}
    // Selected simple type: freeTypeVariableName canonical None,
    // independent empty source subNodes, no callback.
    _,known:=sourceParserSimpleTypeTag(t);return false,known
}
func sourcePositiveTypeSubstitutionReduced(x *PTypeSubstitutionBase)(bool,bool){
    o,known:=sourcePositiveTypeSubstitutionFields(x);if !known{return false,false}
    values:=&sourceParserSubValues{o.mapping}
    result,known:=true,true
    values.mapping.source.Each(func(p scalachamp.MapEntry[string,PType])bool{
        free,k:=sourceParserSubLeafExistsFree(p.Value,func(name string)(bool,bool){
            // Exact original m.contains, not substitution.get/Some.
            return values.mapping.source.Contains(name)
        })
        if !k{known=false;return false}
        if free{result=false;return false};return true
    })
    return result,known
}
func sourceParserSubstitutionBaseOf(s PTypeSubstitution)(*PTypeSubstitutionBase,bool){
    switch x:=s.(type){
    case *PTypeSubstitutionImpl:if x!=nil{return &x.PTypeSubstitutionBase,true}
    case *PTypeRenaming:if x!=nil{return &x.PTypeSubstitutionBase,true}
    }
    return nil,false
}
func sourceNewParserTypeSubstitution(m *sourceParserSubMap,generalise bool)(*PTypeSubstitutionImpl,bool){
    if !sourceParserSubMapKnown(m){return nil,false}
    if m.source.Len()==0{
        if m.source.Factory()!=scalachamp.SmallMapFactory{return nil,false}
        return sourceNewEmptyTypeSubstitution(generalise)
    }
    x:=&PTypeSubstitutionImpl{}
    if !sourceBindPositiveTypeSubstitution(x,&x.PTypeSubstitutionBase,m,generalise){return nil,false}
    return x,true
}
func sourceBindPositiveTypeSubstitution(self PTypeSubstitution,base *PTypeSubstitutionBase,m *sourceParserSubMap,generalise bool)bool{
    actual,known:=sourceParserSubstitutionBaseOf(self)
    if !known||actual!=base||base.sourceEmptySubstitution!=nil||base.sourcePositiveSubstitution!=nil||!sourceParserSubMapKnown(m)||m.source.Len()==0{return false}
    // Native map projection is compatibility only; source callbacks
    // and map get/order use the retained actual private carrier.
    raw:=rt.MapOf[string,PType]()
    m.source.Each(func(p scalachamp.MapEntry[string,PType])bool{raw=raw.Updated(p.Key,p.Value);return true})
    *base=PTypeSubstitutionBase{m:raw,canGeneralise:generalise}
    base.InitSelf(self)
    o:=&sourcePositiveTypeSubstitutionOwner{self,base,m,raw,generalise}
    base.sourcePositiveSubstitution=o
    // Original independent m.values.forall (constructor require),
    // then original assert(isFullyReduced) distinct values view.
    validity:=&sourceParserSubValues{m}
    valid:=validity.mapping.source.Each(func(p scalachamp.MapEntry[string,PType])bool{
        v,known:=sourceParserSubLeafValid(p.Value);return known&&v
    })
    if !valid{return false} // original diagnostic formatter held
    reduced,known:=sourcePositiveTypeSubstitutionReduced(base)
    if !known||!reduced{return false}
    _,known=sourcePositiveTypeSubstitutionFields(base);return known
}
