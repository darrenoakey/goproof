// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala74–143 actual CollectionType typeArguments, values.forall
// and make after exact retained source derived Map lookup.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceSilverCollectionValue(o *sourceSilverCollectionTypeOwner,key *TypeVar)(Type,bool){
    v,found,k:=o.mapping.owner.source.Get(key)
    if !k{return nil,false}
    if !found{panic(rt.NewNoSuchElementException("key not found: "+key.String()))}
    return v,true
}
func sourceSilverCollectionArguments(t Type)sourcewriterlist.List[Type]{
    o,k:=sourceSilverCollectionFields(t);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection arguments owner"})}
    // Original actual parameter List.map(typVarsMap(_)).
    v,k:=sourcewriterlist.MapQualified(o.params,func(key *TypeVar)(Type,bool){return sourceSilverCollectionValue(o,key)})
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection argument lookup"})}
    return v
}
func sourceSilverCollectionConcrete(t Type)bool{
    o,k:=sourceSilverCollectionFields(t);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection concrete owner"})}
    view:=&sourceDomainTypeMapNValues{owner:o.mapping.owner}
    // Original actual fresh values view, forall callback in source Map order.
    answer,known:=true,true
    completed:=view.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        v:=e.Value
        if sourceSiliconEmbeddingKnown(v){answer=v.IsConcrete();return answer}
        switch x:=v.(type){
        case *SeqType,*SetType,*MultisetType,*MapType:
            if !sourceSilverCollectionMarked(v){known=false;return false};answer=sourceSilverCollectionConcrete(v)
        case *DomainType:
            if ScopedSourceListDomainTypeMarked(x){answer=sourceListDomainTypeIsConcrete(x)}else if ScopedSourceEmptyDomainTypeMarked(x){answer=sourceEmptyDomainTypeIsConcrete(x)}else if ScopedSourceVectorDomainTypeMarked(x){answer=sourceVectorDomainTypeIsConcrete(x)}else if ScopedSourceDomainTypeMarked(x){answer=sourceDomainTypeIsConcrete(x)}else{known=false;return false}
        case *TypeVar:if !sourceDomainTypeKeyKnown(x){known=false;return false};answer=x.IsConcrete()
        case AtomicType:if _,k:=SourceMeasureTypeTag(x);!k{known=false;return false};answer=x.IsConcrete()
        default:known=false;return false
        }
        return answer
    })
    if !known||(!completed&&answer){panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection value concrete"})}
    return answer
}
func sourceSilverCollectionSubstitute(t Type,s sourceTypeSubstitution)(Type,bool){
    o,k:=sourceSilverCollectionFields(t);if !k||!s.known(){return nil,false}
    // Actual typVarsMap(typeParameter) then independent substitute.
    first,k:=sourceSilverCollectionValue(o,o.firstParam);if !k{return nil,false}
    first,k=sourceScopedTypeSubstitute(first,s);if !k{return nil,false}
    switch t.(type){
    case *SeqType:return sourceNewSilverCollectionType("SeqType",first)
    case *SetType:return sourceNewSilverCollectionType("SetType",first)
    case *MultisetType:return sourceNewSilverCollectionType("MultisetType",first)
    case *MapType:
        // Original independent Map value lookup/substitute after key.
        second,k:=sourceSilverCollectionValue(o,o.secondParam);if !k{return nil,false}
        second,k=sourceScopedTypeSubstitute(second,s);if !k{return nil,false}
        return sourceNewSilverMapType(first,second)
    }
    return nil,false
}
