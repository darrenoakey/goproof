// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala482–502/850–856 actual selected positive PTypeRenaming
// superclass constructor, retained String map and actual fresh names.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceParserRenamingBinding struct{key,value string}
type sourceParserRenamingOwner struct{
    self *PTypeRenaming
    mapping scalachamp.Map[string,string]
    native rt.Map[string,string]
}
var sourceParserRenamingOps=func()*scalachamp.MapOps[string,string]{
    keys,known:=sourceDeclarationMapKeys();if !known{return nil}
    ops,known:=scalachamp.NewMapOps(keys,func(a,b string)(bool,bool){return false,false});if !known{return nil}
    return ops
}()
func sourceParserRenamingFields(x *PTypeRenaming)(*sourceParserRenamingOwner,bool){
    if x==nil||x.Self()!=x||x.sourceRenaming==nil{return nil,false}
    o:=x.sourceRenaming
    if o.self!=x||o.native!=x.mm||!o.mapping.Valid(){return nil,false}
    if o.mapping.Len()==0{
        if o.mapping.Factory()!=scalachamp.SmallMapFactory||!o.native.IsEmpty(){return nil,false}
        if _,known:=sourceEmptyTypeSubstitutionFields(&x.PTypeSubstitutionBase);!known{return nil,false}
    }else if _,known:=sourcePositiveTypeSubstitutionFields(&x.PTypeSubstitutionBase);!known{return nil,false}
    return o,o.mapping.Each(func(p scalachamp.MapEntry[string,string])bool{
        return utf8.ValidString(p.Key)&&utf8.ValidString(p.Value)
    })
}
func sourceParserNewRenaming(m scalachamp.Map[string,string])(*PTypeRenaming,bool){
    if !m.Valid()||m.Len()==0&&m.Factory()!=scalachamp.SmallMapFactory{return nil,false}
    // Original superclass argument mm.map with fresh Tuple2
    // input, actual fresh TypeVar(value), fresh output Tuple2,
    // immediate mapFactory builder add before next callback.
    builder,known:=scalachamp.NewMapBuilder(sourceParserSubMapOps,m.Factory());if !known{return nil,false}
    if !m.Each(func(p scalachamp.MapEntry[string,string])bool{
        in:=&sourceParserRenamingBinding{p.Key,p.Value}
        key:=in.key
        value:=sourceParserTypeVar(in.value)
        out:=&sourceParserSubBinding{key,value}
        return builder.Add(out.key,out.value)
    }){return nil,false}
    mapping:=&sourceParserSubMap{source:builder.Result()};mapping.self=mapping
    raw:=rt.MapOf[string,string]()
    m.Each(func(p scalachamp.MapEntry[string,string])bool{raw=raw.Updated(p.Key,p.Value);return true})
    x:=&PTypeRenaming{mm:raw}
    if mapping.source.Len()==0{
        if !sourceBindEmptyTypeSubstitution(x,&x.PTypeSubstitutionBase,false){return nil,false}
    }else if !sourceBindPositiveTypeSubstitution(x,&x.PTypeSubstitutionBase,mapping,false){return nil,false}
    x.sourceRenaming=&sourceParserRenamingOwner{x,m,raw}
    _,known=sourceParserRenamingFields(x);return x,known
}
func sourceParserRenamingGet(x *PTypeRenaming,key string)(sourceoption.Option[string],bool){
    no:=sourceoption.None[string]()
    o,known:=sourceParserRenamingFields(x);if !known{return no,false}
    v,found,known:=o.mapping.Get(key);if !known{return no,false}
    if !found{return no,true};return sourceoption.Some(v),true
}
func sourceParserRenamingName(x *PTypeRenaming,key string)(string,bool){
    option,known:=sourceParserRenamingGet(x,key);if !known{return "",false}
    if option.IsEmpty(){return key,true}
    return option.Get(),true
}
func sourceParserFreshTypeSubstitution(tvns sourcewriterlist.List[string],domain sourceoption.Option[string])(*PTypeRenaming,bool){
    if !tvns.Known()||!domain.Known(){return nil,false}
    // Actual shared AtomicInteger.getAndIncrement once before map.
    index:=pTypeVarLastIndex.Add(1)-1
    pairs,known:=sourcewriterlist.MapQualified(tvns,func(tv string)(*sourceParserRenamingBinding,bool){
        if !utf8.ValidString(tv){return nil,false}
        name:=tv
        // Original domainName match in each callback, retained option.
        if !domain.IsEmpty(){
            dn:=domain.Get();if !utf8.ValidString(dn){return nil,false}
            name=dn+PTypeVar.DomainNameSep()+tv
        }
        return &sourceParserRenamingBinding{tv,PTypeVar.getFreshName(name,int(index))},true
    });if !known{return nil,false}
    builder,known:=scalachamp.NewMapBuilder(sourceParserRenamingOps,scalachamp.SmallMapFactory);if !known{return nil,false}
    if !sourcewriterlist.Forall(pairs,func(p *sourceParserRenamingBinding)bool{return builder.Add(p.key,p.value)}){return nil,false}
    return sourceParserNewRenaming(builder.Result())
}
func sourceParserFreshTypeSubstitutionPTVs(tvs sourcewriterlist.List[*PDomainType])(*PTypeRenaming,bool){
    if !tvs.Known()||!sourcewriterlist.Forall(tvs,func(t *PDomainType)bool{
        if _,known:=sourceParserNullaryDomain(t);!known{return false};return t.IsTypeVar()
    }){return nil,false}
    // Original independent strict name map before default None and
    // actual freshTypeSubstitution.
    names:=sourcewriterlist.Map(tvs,func(t *PDomainType)string{return t.Domain().Name()})
    return sourceParserFreshTypeSubstitution(names,sourceoption.None[string]())
}
