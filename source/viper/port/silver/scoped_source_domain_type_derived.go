// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala74–83 selected marked DomainType actual derived List.map
// and Map1.values.forall. Source option and original Type callbacks.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
// Original typeParameters.map(typVarsMap(_)). Complete immutable
// left List map through actual Map.apply; no raw key/value projection.
func sourceDomainTypeArguments(x *DomainType)sourcewriterlist.List[Type]{
    if !scopedSourceDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainType.typeArguments"})}
    return sourcewriterlist.Map(x.sourceDomainType.params,func(k *TypeVar)Type{
        value,found,known:=x.sourceDomainType.full.value.Get(k)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainType argument lookup"})}
        if !found{panic(rt.NewNoSuchElementException("key not found: "+k.String()))}
        return value
    })
}
type sourceDomainTypeValuesView struct{owner *sourceDomainTypeMap1}
func sourceDomainTypeIsConcrete(x *DomainType)bool{
    if !scopedSourceDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainType.isConcrete"})}
    // Actual MapOps.values allocates a fresh view. Map1 iterator
    // yields the one stored original value, then forall callback.
    values:=&sourceDomainTypeValuesView{owner:x.sourceDomainType.full}
    v:=values.owner.pair.value
    if sourceSiliconEmbeddingKnown(v){return v.IsConcrete()}
    switch t:=v.(type){
    case *SeqType,*SetType,*MultisetType,*MapType:return sourceSilverCollectionConcrete(v)
    case *DomainType:
        if ScopedSourceListDomainTypeMarked(t){return sourceListDomainTypeIsConcrete(t)}
        if ScopedSourceEmptyDomainTypeMarked(t){return sourceEmptyDomainTypeIsConcrete(t)}
        if ScopedSourceVectorDomainTypeMarked(t){return sourceVectorDomainTypeIsConcrete(t)}
        if !ScopedSourceDomainTypeMarked(t){panic(SourceAnnotationInfoUnavailable{Stage:"actual source nested DomainType.isConcrete"})}
        return sourceDomainTypeIsConcrete(t)
    case *TypeVar:
        if !sourceDomainTypeKeyKnown(t){panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeVar.isConcrete"})}
        return t.IsConcrete()
    case AtomicType:
        // Only previously known actual Type product domain; actual
        // AtomicType original lazy isConcrete returns true.
        if _,known:=SourceMeasureTypeTag(t);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source AtomicType.isConcrete"})}
        return t.IsConcrete()
    default:
        // Original CollectionType derived map and extension
        // concrete callback require separate source owners.
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainType value isConcrete"})
    }
}
