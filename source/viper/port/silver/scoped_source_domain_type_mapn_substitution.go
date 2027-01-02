// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala178–181 actual source DomainType.make on retained
// singleton/Vector params and compact or promoted Map input.
package silver
import "gobra-direct/viper/deps/scalachamp"
type sourceTypeSubstitution struct{map0 ScopedSourceDomainTypeMap0;map1 ScopedSourceDomainTypeMap1;mapN ScopedSourceDomainTypeMapN}
func(s sourceTypeSubstitution)known()bool{
 n:=0;if s.map0.known(){n++};if s.map1.known(){n++};if s.mapN.known(){n++};return n==1
}
func(s sourceTypeSubstitution)getOrElse(t *TypeVar)(Type,bool){
    if !s.known(){return nil,false}
    fallback:=func()(Type,bool){return t,true}
    // Actual canonical EmptyMap.getOrElse invokes only the default.
    if s.map0.known(){return fallback()}
    if s.map1.known(){return s.map1.owner.value.GetOrElse(t,fallback)}
    return s.mapN.owner.source.GetOrElse(t,fallback)
}
func ScopedSourceVectorDomainTypePartialMap(x *DomainType)(ScopedSourceDomainTypeMapN,bool){
    if !scopedSourceVectorDomainTypeKnown(x){return ScopedSourceDomainTypeMapN{},false}
    return x.sourceVectorDomainType.partial,true
}
func ScopedSourceVectorDomainTypeFullMap(x *DomainType)(ScopedSourceDomainTypeMapN,bool){
    if !scopedSourceVectorDomainTypeKnown(x){return ScopedSourceDomainTypeMapN{},false}
    return x.sourceVectorDomainType.full,true
}
func sourceVectorDomainTypeMakeKeys(x *DomainType)bool{
    o:=x.sourceVectorDomainType
    // Original reversed assertion: full Map.keys.toSet first (fresh
    // immutable keyset view; empty knownSize0 canonical Set.empty),
    // then independent parameter Vector.toSet.
    left:=&sourceDomainTypeMapNKeySet{owner:o.full.owner}
    right,known:=sourceVectorDomainTypeMakeSet(o)
    if !known||left.owner.source.Len()!=right.Len(){return false}
    if right.Len()==0{return true}
    equal,known:=true,true
    completed:=left.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        equal,known=right.Contains(e.Key);return equal&&known
    })
    return completed&&known&&equal
}
func sourceScopedTypeSubstitute(typ Type,s sourceTypeSubstitution)(Type,bool){
    if !s.known()||!sourcePureFunctionNodeOwned(typ){return nil,false}
    if sourceSiliconEmbeddingKnown(typ){return typ,true} // original ViperEmbedding.substitute identity
    switch t:=typ.(type){
    case *SeqType,*SetType,*MultisetType,*MapType:return sourceSilverCollectionSubstitute(typ,s)
    case AtomicType:
        if _,known:=SourceMeasureTypeTag(t);!known{return nil,false};return t,true
    case *TypeVar:
        if !sourceDomainTypeKeyKnown(t){return nil,false}
        return s.getOrElse(t)
    case *DomainType:
        if ScopedSourceListDomainTypeMarked(t){return sourceListDomainTypeSubstitute(t,s)}
        if ScopedSourceEmptyDomainTypeMarked(t){return sourceEmptyDomainTypeSubstitute(t,s)}
        if ScopedSourceVectorDomainTypeMarked(t){
            if !scopedSourceVectorDomainTypeKnown(t)||!sourceVectorDomainTypeMakeKeys(t){return nil,false}
            o:=t.sourceVectorDomainType
            // Actual full Map.map uses its concrete source mapFactory:
            // callback fresh input Tuple2, recursive substitute then
            // fresh output Tuple2, add to builder before next callback.
            builder,known:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,o.full.owner.source.Factory())
            if !known{return nil,false}
            if !o.full.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
                p:=NewScopedSourceTypeBinding(e.Key,e.Value)
                value,known:=sourceScopedTypeSubstitute(p.value,s);if !known{return false}
                mapped:=NewScopedSourceTypeBinding(p.key,value)
                return mapped.known()&&builder.Add(mapped.key,mapped.value)
            }){return nil,false}
            mapped,known:=sourceDomainTypeMapNResult(builder.Result())
            if !known{return nil,false}
            return NewScopedSourceVectorDomainType(t.domainName,mapped,o.params)
        }
        if !scopedSourceDomainTypeKnown(t)||!sourceDomainTypeMakeKeys(t){return nil,false}
        o:=t.sourceDomainType
        input:=&sourceDomainTypeBinding{o.full.pair.key,o.full.pair.value}
        value,known:=sourceScopedTypeSubstitute(input.value,s)
        if !known{return nil,false}
        mapped,known:=sourceDomainTypeMap1Build(&sourceDomainTypeBinding{input.key,value})
        if !known{return nil,false}
        return sourceDomainTypeNew(t.domainName,mapped,o.params)
    default:
        return nil,false // existing collection/extension source owner held
    }
}
func sourceVectorMapTypeSubstitute(typ Type,m ScopedSourceDomainTypeMapN)(Type,bool){
    return sourceScopedTypeSubstitute(typ,sourceTypeSubstitution{mapN:m})
}
