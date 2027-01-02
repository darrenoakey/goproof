// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Type.scala152–164 List typeParameters and immutable MapN
// owner, distinct from previously admitted empty/singleton/Vector.
package silver
import("unicode/utf8";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type scopedSourceListDomainTypeOwner struct{
    self *DomainType
    name string
    partial,full ScopedSourceDomainTypeMapN
    params sourcewriterlist.List[*TypeVar]
    check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceListDomainTypeMarked(x *DomainType)bool{return x!=nil&&x.sourceListDomainType!=nil}
func sourceDomainTypeMapNBuildList(pairs sourcewriterlist.List[*ScopedSourceTypeBinding])(ScopedSourceDomainTypeMapN,bool){
    var no ScopedSourceDomainTypeMapN
    if !pairs.Known(){return no,false}
    builder,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return no,false}
    if !sourcewriterlist.Forall(pairs,func(p *ScopedSourceTypeBinding)bool{return p.known()&&builder.Add(p.key,p.value)}){return no,false}
    return sourceDomainTypeMapNResult(builder.Result())
}
func sourceNewListDomainType(name string,partial ScopedSourceDomainTypeMapN,params sourcewriterlist.List[*TypeVar])(*DomainType,bool){
    if !partial.known()||!params.Known(){return nil,false}
    x:=&DomainType{domainName:name,partialTypVarsMap:partial.owner.native,typeParameters:params.Values()}
    x.InitSelf(x)
    // Original complete List.map before independently to(Map) builder.
    pairs,k:=sourcewriterlist.MapQualified(params,func(tp *TypeVar)(*ScopedSourceTypeBinding,bool){
        if !sourceDomainTypeKeyKnown(tp){return nil,false}
        v,k:=partial.owner.source.GetOrElse(tp,func()(Type,bool){return tp,true})
        if !k{return nil,false}
        return NewScopedSourceTypeBinding(tp,v),true
    });if !k{return nil,false}
    full,k:=sourceDomainTypeMapNBuildList(pairs);if !k{return nil,false}
    x.typVarsMap=full.owner.native
    x.sourceListDomainType=&scopedSourceListDomainTypeOwner{self:x,name:name,params:params,partial:partial,full:full}
    return x,scopedSourceListDomainTypeKnown(x)
}
func scopedSourceListDomainTypeKnown(x *DomainType)bool{
    if !ScopedSourceListDomainTypeMarked(x)||x.Self()!=x||x.sourceDomainType!=nil||x.sourceEmptyDomainType!=nil||x.sourceVectorDomainType!=nil{return false}
    o:=x.sourceListDomainType
    if o.self!=x||o.name!=x.domainName||!o.partial.known()||!o.full.known()||o.partial.owner.native!=x.partialTypVarsMap||o.full.owner.native!=x.typVarsMap||!sourceProgramListMatches(o.params,x.typeParameters){return false}
    return sourcewriterlist.Forall(o.params,sourceDomainTypeKeyKnown)
}
func sourceListDomainTypeEqual(a,b *DomainType)(bool,bool){
    if !scopedSourceListDomainTypeKnown(a)||!scopedSourceListDomainTypeKnown(b){return false,false}
    if a==b{return true,true}
    x,y:=a.sourceListDomainType,b.sourceListDomainType
    same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
    return sourceDomainTypeMapNEqual(x.partial,y.partial,SourceTypeEqual)
}
func sourceListDomainTypeHash(x *DomainType)(uint32,bool){
    if !scopedSourceListDomainTypeKnown(x){return 0,false}
    o:=x.sourceListDomainType
    name,k:=scalavalue.ScalaUTF16StringHash(o.name);if !k{return 0,false}
    hash,k:=sourceDomainTypeMapNHash(o.partial);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DomainType",name,hash)
}
func sourceListDomainTypeSubtype(a,b *DomainType)(bool,bool){
    if !scopedSourceListDomainTypeKnown(a)||!scopedSourceListDomainTypeKnown(b){return false,false}
    x,y:=a.sourceListDomainType,b.sourceListDomainType
    if !utf8.ValidString(x.name)||!utf8.ValidString(y.name){return false,false}
    if x.name!=y.name{return false,true}
    answer,known:=true,true
    completed:=x.full.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        pair:=NewScopedSourceTypeBinding(e.Key,e.Value)
        v,found,k:=y.full.owner.source.Get(pair.key);if !k{known=false;return false}
        opt:=sourceoption.None[Type]();if found{opt=sourceoption.Some(v)}
        if opt.IsEmpty(){answer=false;return false}
        answer,known=sourceSingletonDomainSubtype(pair.value,opt.Get())
        return answer&&known
    })
    if !known||(!completed&&answer){return false,false}
    return answer,true
}
func sourceListDomainTypeMakeSet(o *scopedSourceListDomainTypeOwner)(scalachamp.Set[*TypeVar],bool){
    var no scalachamp.Set[*TypeVar]
    keys,k:=sourceDomainTypeKeyOps();if !k{return no,false}
    builder,k:=scalachamp.NewBuilder(keys,scalachamp.SetFactory);if !k{return no,false}
    if !sourcewriterlist.Forall(o.params,builder.Add){return no,false}
    return builder.Result(),true
}
func sourceListDomainTypeCheck(x *DomainType)[]*ConsistencyError{
    if !scopedSourceListDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType check owner"})}
    o:=x.sourceListDomainType
    actual,k:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        left,k:=sourceListDomainTypeMakeSet(o);if !k{return nil,false}
        view:=&sourceDomainTypeMapNKeySet{owner:o.full.owner}
        size:=view.owner.source.Len()
        if left.Len()!=size{return nil,false}
        if size!=0{
            equal,known:=true,true
            completed:=left.Each(func(v *TypeVar)bool{equal,known=view.owner.source.Contains(v);return equal&&known})
            if !completed||!equal||!known{return nil,false}
        }
        o.check=sourcewriterlist.Nil[*ConsistencyError]()
        return o.check.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType check"})}
    return actual
}
func sourceListDomainTypeArguments(x *DomainType)sourcewriterlist.List[Type]{
    if !scopedSourceListDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType.arguments"})}
    o:=x.sourceListDomainType
    result,k:=sourcewriterlist.MapQualified(o.params,func(t *TypeVar)(Type,bool){
        v,found,k:=o.full.owner.source.Get(t);if !k{return nil,false}
        if !found{panic(rt.NewNoSuchElementException("key not found: "+t.String()))}
        return v,true
    });if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType argument lookup"})}
    return result
}
func sourceListDomainTypeIsConcrete(x *DomainType)bool{
    if !scopedSourceListDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType isConcrete"})}
    values:=&sourceDomainTypeMapNValues{owner:x.sourceListDomainType.full.owner}
    answer,known:=true,true
    completed:=values.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{
        if sourceSiliconEmbeddingKnown(e.Value){answer=e.Value.IsConcrete();return answer}
        switch v:=e.Value.(type){
        case *SeqType,*SetType,*MultisetType,*MapType:
            if !sourceSilverCollectionMarked(e.Value){known=false;return false};answer=sourceSilverCollectionConcrete(e.Value)
        case *DomainType:
            if ScopedSourceListDomainTypeMarked(v){answer=sourceListDomainTypeIsConcrete(v)}else if ScopedSourceEmptyDomainTypeMarked(v){answer=sourceEmptyDomainTypeIsConcrete(v)}else if ScopedSourceVectorDomainTypeMarked(v){answer=sourceVectorDomainTypeIsConcrete(v)}else if ScopedSourceDomainTypeMarked(v){answer=sourceDomainTypeIsConcrete(v)}else{known=false;return false}
        case *TypeVar:if !sourceDomainTypeKeyKnown(v){known=false;return false};answer=v.IsConcrete()
        case AtomicType:if _,k:=SourceMeasureTypeTag(v);!k{known=false;return false};answer=v.IsConcrete()
        default:known=false;return false
        }
        return answer
    })
    if !known||(!completed&&answer){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainType concrete value"})}
    return answer
}
