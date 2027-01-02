// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala427–441/728–770 actual selected substitution
// lookup, substitute, strict map, insert and compact replace.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParserSubstitutionGet(s PTypeSubstitution,key string)(sourceoption.Option[PType],bool){
    o,known:=sourceParserSubProductOf(s);if !known{return sourceoption.None[PType](),false}
    if o.positive==nil{return sourceoption.None[PType](),true}
    return sourceParserSubMapGet(o.positive,key)
}
func sourceParserSubstitutionMapContains(s PTypeSubstitution,key string)(bool,bool){
    o,known:=sourceParserSubProductOf(s);if !known{return false,false}
    if o.positive==nil{return false,true}
    return o.positive.source.Contains(key)
}
func sourceParserSelectedSubstitute(t PType,s PTypeSubstitution)(PType,bool){
    if !sourceParserSubLeafKnown(t){return nil,false}
    if _,known:=sourceParserSubProductOf(s);!known{return nil,false}
    if c,ok:=sourceParserCollectionClass(t);ok{return sourceParserCollectionSubstitute(c,s,sourceParserSelectedSubstitute)}
    if d,ok:=t.(*PDomainType);ok{
        // Actual require kind before type variable branch.
        if d.Kind()!=DomainObj&&d.Kind()!=TypeVarObj&&d.Kind()!=Undeclared{return nil,false}
        if d.IsTypeVar(){
            // isDefinedAt -> contains -> get Option, then actual
            // independent repeated domain.name and get.get.
            first,known:=sourceParserSubstitutionGet(s,d.Domain().Name());if !known{return nil,false}
            if first.IsEmpty(){return d,true}
            actual,known:=sourceParserSubstitutionGet(s,d.Domain().Name());if !known||actual.IsEmpty(){return nil,false}
            return actual.Get(),true
        }
        args,known:=sourceParsedDomainTypeArgs(d);if !known{return nil,false}
        // Actual full strict args.map before independent repeated typeArgs.
        mapped,known:=sourcewriterlist.MapQualified(args,func(a PType)(PType,bool){return sourceParserSelectedSubstitute(a,s)});if !known{return nil,false}
        again,known:=sourceParsedDomainTypeArgs(d);if !known{return nil,false}
        same,known:=sourcewriterlist.Equal(again,mapped,sourceParserSelectedTypeEqual)
        if !known{return nil,false}
        if same{return d,true}
        result,known:=sourceParserDomainWithArgs(d,mapped);if !known{return nil,false}
        result.SetKind(DomainObj)
        return result,true
    }
    return t,true // actual primitive/internal leaf
}
func sourceParserSubstitutionSingleton(name string,t PType)(*PTypeSubstitutionImpl,bool){
    // Original Map(a -> b), actual fresh tuple inside Seq varargs.
    binding:=&sourceParserSubBinding{name,t}
    m,known:=sourceNewParserSubMap(sourcewriterlist.Literal(binding));if !known{return nil,false}
    return sourceNewParserTypeSubstitution(m,false)
}
func sourceParserSubstitutionSubstitute(s PTypeSubstitution,name string,t PType)(*PTypeSubstitutionImpl,bool){
    o,known:=sourceParserSubProductOf(s);if !known{return nil,false}
    // Original require(!contains(a)) via actual get Option.
    existing,known:=sourceParserSubstitutionGet(s,name);if !known||!existing.IsEmpty(){return nil,false}
    actual,known:=sourceParserSubstitutionSingleton(name,t);if !known{return nil,false}
    // Actual separately constructed receiver Map.map and its
    // factory. Empty Map has no callbacks and canonical Map0.
    if o.positive==nil{return sourceNewEmptyTypeSubstitution(o.generalise)}
    builder,known:=scalachamp.NewMapBuilder(sourceParserSubMapOps,o.positive.source.Factory());if !known{return nil,false}
    if !o.positive.source.Each(func(p scalachamp.MapEntry[string,PType])bool{
        in:=&sourceParserSubBinding{p.Key,p.Value}
        key:=in.key
        value,known:=sourceParserSelectedSubstitute(in.value,actual);if !known{return false}
        out:=&sourceParserSubBinding{key,value}
        return builder.Add(out.key,out.value)
    }){return nil,false}
    result:=&sourceParserSubMap{source:builder.Result()};result.self=result
    return sourceNewParserTypeSubstitution(result,o.generalise)
}
func sourceParserSubstitutionPlus(s PTypeSubstitution,p *sourceParserSubBinding,missing bool)(*PTypeSubstitutionImpl,bool){
    o,known:=sourceParserSubProductOf(s);if !known||p==nil||!sourceParserSubLeafKnown(p.value){return nil,false}
    var m scalachamp.Map[string,PType]
    if o.positive==nil{
        m,known=scalachamp.EmptyMap(sourceParserSubMapOps,scalachamp.SmallMapFactory);if !known{return nil,false}
    }else{
        m=o.positive.source
        // Actual compact updated always fresh; promoted overwrite
        // may retain same HashMap object (String ref identity held).
        if !missing&&m.Factory()==scalachamp.HashMapFactory{return nil,false}
    }
    // A selected insert carries immutable receiver missing-key
    // proof; do not add a second source contains callback.
    updated,known:=m.Updated(p.key,p.value);if !known{return nil,false}
    result:=&sourceParserSubMap{source:updated};result.self=result
    return sourceNewParserTypeSubstitution(result,o.generalise)
}
func sourceParserSubstitutionInsert(s PTypeSubstitution,name string,t PType)(*sourceParserSubstitutionEither,bool){
    // Original require(!m.contains(name)) direct Map.contains.
    found,known:=sourceParserSubstitutionMapContains(s,name);if !known||found{return nil,false}
    substituted,known:=sourceParserSubstitutionSubstitute(s,name,t);if !known{return nil,false}
    // Original actual tuple after substitute, then + and fresh Right.
    result,known:=sourceParserSubstitutionPlus(substituted,&sourceParserSubBinding{name,t},true);if !known{return nil,false}
    return sourceParserSubstitutionRight(result),true
}
func sourceParserSubstitutionReplace(s PTypeSubstitution,name string,t PType)(*PTypeSubstitutionImpl,bool){
    // Original assert(m.contains(name) && canGeneralise).
    exists,known:=sourceParserSubstitutionMapContains(s,name);if !known||!exists{return nil,false}
    o,known:=sourceParserSubProductOf(s);if !known||!o.generalise{return nil,false}
    return sourceParserSubstitutionPlus(s,&sourceParserSubBinding{name,t},false)
}
