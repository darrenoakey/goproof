// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala22–38,74–83,162–164 selected actual Vector parameter
// DomainType with compact or CHAMP full source Map.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceDomainTypeMapNKeySet struct{owner *sourceDomainTypeMapN}
type sourceDomainTypeMapNValues struct{owner *sourceDomainTypeMapN}
func sourceVectorDomainTypeSubtype(a,b *DomainType)(bool,bool){
    if !scopedSourceVectorDomainTypeKnown(a)||!scopedSourceVectorDomainTypeKnown(b){return false,false}
    x,y:=a.sourceVectorDomainType,b.sourceVectorDomainType
    if !utf8.ValidString(x.name)||!utf8.ValidString(y.name){return false,false}
    if x.name!=y.name{return false,true}
    answer,known:=true,true
    completed:=x.full.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        // Original Map.forall receives fresh binding tuple.
        pair:=NewScopedSourceTypeBinding(e.Key,e.Value)
        value,found,k:=y.full.owner.source.Get(pair.key)
        if !k{known=false;return false}
        var opt sourceoption.Option[Type]
        if found{opt=sourceoption.Some(value)}else{opt=sourceoption.None[Type]()}
        if opt.IsEmpty(){answer=false;return false}
        answer,known=sourceSingletonDomainSubtype(pair.value,opt.Get())
        return answer&&known
    })
    if !known||(!completed&&answer){return false,false}
    return answer,true
}
func sourceVectorDomainTypeMakeSet(o *scopedSourceVectorDomainTypeOwner)(scalachamp.Set[*TypeVar],bool){
    keys,known:=sourceDomainTypeKeyOps();if !known{return scalachamp.Set[*TypeVar]{},false}
    if o.params.Len()==0{return scalachamp.Empty(keys,scalachamp.SetFactory)}
    b,known:=scalachamp.NewBuilder(keys,scalachamp.SetFactory);if !known{return scalachamp.Set[*TypeVar]{},false}
    for i:=0;i<o.params.Len();i++{if !b.Add(o.params.At(i)){return scalachamp.Set[*TypeVar]{},false}}
    return b.Result(),true
}
func sourceVectorDomainTypeCheck(x *DomainType)[]*ConsistencyError{
    if !scopedSourceVectorDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source vector DomainType check owner"})}
    o:=x.sourceVectorDomainType
    actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        // Original typeParameters.toSet, then full Map.keys.toSet.
        left,known:=sourceVectorDomainTypeMakeSet(o);if !known{return nil,false}
        view:=&sourceDomainTypeMapNKeySet{owner:o.full.owner}
        size:=view.owner.source.Len()
        // Empty knownSize0 Set.from is canonical Set.empty; retained
        // positive immutable HashKeySet/ImmutableKeySet view otherwise.
        if left.Len()!=size{return nil,false}
        if size!=0{
            equal,known:=true,true
            stop:=left.Each(func(v *TypeVar)bool{equal,known=view.owner.source.Contains(v);return equal&&known})
            if !stop||!equal||!known{return nil,false}
        }
        // Actual derived map key set matches its own source parameter
        // set; false from a corrupted owner is technical; formatter held.
        o.check=sourcewriterlist.Nil[*ConsistencyError]()
        return o.check.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source vector DomainType check"})};return actual
}
func sourceVectorDomainTypeArguments(x *DomainType)sourcewritervec.SourceWriterEffectVector[Type]{
    if !scopedSourceVectorDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source vector DomainType arguments"})}
    o:=x.sourceVectorDomainType
    result,known:=sourcewritervec.Map(o.params,func(k *TypeVar)(Type,bool){
        v,found,known:=o.full.owner.source.Get(k)
        if !known{return nil,false}
        if !found{panic(rt.NewNoSuchElementException("key not found: "+k.String()))}
        return v,true
    })
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source vector DomainType argument lookup"})};return result
}
func sourceVectorDomainTypeIsConcrete(x *DomainType)bool{
    if !scopedSourceVectorDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source vector DomainType.isConcrete"})}
    values:=&sourceDomainTypeMapNValues{owner:x.sourceVectorDomainType.full.owner}
    answer,known:=true,true
    stopped:=values.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        if sourceSiliconEmbeddingKnown(e.Value){answer=e.Value.IsConcrete();return answer}
        switch v:=e.Value.(type){
        case *SeqType,*SetType,*MultisetType,*MapType:
            if !sourceSilverCollectionMarked(e.Value){known=false;return false};answer=sourceSilverCollectionConcrete(e.Value)
        case *DomainType:
            if ScopedSourceListDomainTypeMarked(v){answer=sourceListDomainTypeIsConcrete(v)}else if ScopedSourceEmptyDomainTypeMarked(v){answer=sourceEmptyDomainTypeIsConcrete(v)}else if ScopedSourceVectorDomainTypeMarked(v){answer=sourceVectorDomainTypeIsConcrete(v)}else if ScopedSourceDomainTypeMarked(v){answer=sourceDomainTypeIsConcrete(v)}else{known=false;return false}
        case *TypeVar:
            if !sourceDomainTypeKeyKnown(v){known=false;return false};answer=v.IsConcrete()
        case AtomicType:
            if _,k:=SourceMeasureTypeTag(v);!k{known=false;return false};answer=v.IsConcrete()
        default:known=false;return false
        }
        return answer
    })
    if !known||(!stopped&&answer){panic(SourceAnnotationInfoUnavailable{Stage:"actual source vector DomainType value isConcrete"})}
    return answer
}
