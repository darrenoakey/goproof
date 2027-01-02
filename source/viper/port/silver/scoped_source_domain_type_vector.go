// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Tuple library vector type parameter and immutable
// Map.from binding builder, Type.scala152–161. Concrete source map
// key callbacks retained; native Map is a defensive projection.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type ScopedSourceTypeBinding struct{
    self *ScopedSourceTypeBinding
    key *TypeVar
    value Type
}
func NewScopedSourceTypeBinding(k *TypeVar,v Type)*ScopedSourceTypeBinding{
    p:=&ScopedSourceTypeBinding{key:k,value:v};p.self=p;return p
}
func(p *ScopedSourceTypeBinding)known()bool{return p!=nil&&p.self==p&&sourceDomainTypeKeyKnown(p.key)&&sourcePureFunctionNodeOwned(p.value)}
type sourceDomainTypeMapN struct{
    self *sourceDomainTypeMapN
    source scalachamp.Map[*TypeVar,Type]
    native rt.Map[*TypeVar,Type]
    entries []rt.Tuple2[*TypeVar,Type] // private stored occurrence projection
    empty *scopedSourceDomainMap0Cell
}
type ScopedSourceDomainTypeMapN struct{owner *sourceDomainTypeMapN}
func(m ScopedSourceDomainTypeMapN)known()bool{
    o:=m.owner
    if o==nil||o.self!=o||!o.source.Valid()||o.source.Len()!=o.native.Len()||len(o.entries)!=o.source.Len(){return false}
    if o.source.Len()==0{if o.empty!=scopedSourceDomainMap0{return false}}else if o.empty!=nil{return false}
    // Technical validation of the private stored occurrence projection,
    // not a new source Map iterator or type hash/equality callback.
    for _,e:=range o.entries{if !sourceDomainTypeKeyKnown(e.F1)||!sourcePureFunctionNodeOwned(e.F2){return false}}
    return true
}
// Same actual immutable TypeVar key domain for all selected MapN
// constructors; stored hash compatibility is not guessed from Go type.
var sourceDomainTypeMapNOps=func()*scalachamp.MapOps[*TypeVar,Type]{
    keys,known:=sourceDomainTypeKeyOps();if !known{return nil}
    ops,known:=scalachamp.NewMapOps(keys,SourceTypeSame);if !known{return nil};return ops
}()
func sourceDomainTypeMapNBuild(pairs sourcewritervec.SourceWriterEffectVector[*ScopedSourceTypeBinding])(ScopedSourceDomainTypeMapN,bool){
    var no ScopedSourceDomainTypeMapN
    if !pairs.Known(){return no,false}
    builder,known:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !known{return no,false}
    for i:=0;i<pairs.Len();i++{p:=pairs.At(i);if !p.known()||!builder.Add(p.key,p.value){return no,false}}
    return sourceDomainTypeMapNResult(builder.Result())
}
func sourceDomainTypeMapNResult(m scalachamp.Map[*TypeVar,Type])(ScopedSourceDomainTypeMapN,bool){
    var no ScopedSourceDomainTypeMapN
    if !m.Valid()||m.Len()==0&&m.Factory()!=scalachamp.SmallMapFactory{return no,false}
    var entries []rt.Tuple2[*TypeVar,Type]
    if !m.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{entries=append(entries,rt.T2(e.Key,e.Value));return true}){return no,false}
    owner:=&sourceDomainTypeMapN{source:m,native:rt.MapOf(entries...),entries:entries}
    owner.self=owner
    if m.Len()==0{owner.empty=scopedSourceDomainMap0}
    return ScopedSourceDomainTypeMapN{owner:owner},true
}
func NewScopedSourceDomainTypeMapN(pairs sourcewritervec.SourceWriterEffectVector[*ScopedSourceTypeBinding])(ScopedSourceDomainTypeMapN,bool){
    return sourceDomainTypeMapNBuild(pairs)
}
type scopedSourceVectorDomainTypeOwner struct{
    self *DomainType
    name string
    partial,full ScopedSourceDomainTypeMapN
    params sourcewritervec.SourceWriterEffectVector[*TypeVar]
    check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceVectorDomainTypeMarked(x *DomainType)bool{return x!=nil&&x.sourceVectorDomainType!=nil}
func NewScopedSourceVectorDomainType(name string,partial ScopedSourceDomainTypeMapN,params sourcewritervec.SourceWriterEffectVector[*TypeVar])(*DomainType,bool){
    if !partial.known()||!params.Known(){return nil,false}
    x:=&DomainType{domainName:name,partialTypVarsMap:partial.owner.native,typeParameters:params.Values()}
    x.InitSelf(x)
    // Actual complete strict Vector.map of each fresh Tuple2,
    // original getOrElse with lazy exact parameter default.
    pairs,known:=sourcewritervec.Map(params,func(tp *TypeVar)(*ScopedSourceTypeBinding,bool){
        if !sourceDomainTypeKeyKnown(tp){return nil,false}
        v,known:=partial.owner.source.GetOrElse(tp,func()(Type,bool){return tp,true})
        if !known{return nil,false};return NewScopedSourceTypeBinding(tp,v),true
    })
    if !known{return nil,false}
    full,known:=sourceDomainTypeMapNBuild(pairs);if !known{return nil,false}
    x.typVarsMap=full.owner.native
    x.sourceVectorDomainType=&scopedSourceVectorDomainTypeOwner{self:x,name:name,partial:partial,full:full,params:params}
    return x,scopedSourceVectorDomainTypeKnown(x)
}
func scopedSourceVectorDomainTypeKnown(x *DomainType)bool{
    if !ScopedSourceVectorDomainTypeMarked(x)||x.Self()!=x||x.sourceDomainType!=nil||x.sourceEmptyDomainType!=nil||x.sourceListDomainType!=nil{return false}
    o:=x.sourceVectorDomainType
    if o.self!=x||o.name!=x.domainName||!o.partial.known()||!o.full.known()||o.partial.owner.native!=x.partialTypVarsMap||o.full.owner.native!=x.typVarsMap||!o.params.Known()||o.params.Len()!=len(x.typeParameters){return false}
    for i,p:=range x.typeParameters{if !sourceDomainTypeKeyKnown(p)||p!=o.params.At(i){return false}}
    return true
}
func sourceDomainTypeMapNEqual(a,b ScopedSourceDomainTypeMapN,equal func(Type,Type)(bool,bool))(bool,bool){
    if !a.known()||!b.known()||equal==nil{return false,false}
    x,y:=a.owner,b.owner
    if x==y||x.empty!=nil&&x.empty==y.empty{return true,true}
    // Actual HashMap/HashMap root equality and mixed/compact
    // lookup fallback are independently selected by retained factory.
    return scalachamp.SourceMapValueEqual(x.source,y.source,equal)
}
func sourceVectorDomainTypeEqual(a,b *DomainType)(bool,bool){
    if !scopedSourceVectorDomainTypeKnown(a)||!scopedSourceVectorDomainTypeKnown(b){return false,false}
    if a==b{return true,true}
    x,y:=a.sourceVectorDomainType,b.sourceVectorDomainType
    if !utf8.ValidString(x.name)||!utf8.ValidString(y.name){return false,false}
    if x.name!=y.name{return false,true}
    return sourceDomainTypeMapNEqual(x.partial,y.partial,SourceTypeEqual)
}
func sourceDomainTypeMapNHash(m ScopedSourceDomainTypeMapN)(uint32,bool){
    if !m.known(){return 0,false}
    var tupleHashes []uint32
    // Actual HashMap uses cached original key hash and reverse
    // key/value tuple-hash iterator; compact Map hashes keys anew.
    if !scalachamp.SourceMapEachForHash(m.owner.source,func(k uint32,value Type)bool{
        v,known:=SourceTypeHash(value);if !known{return false}
        h,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",k,v);if !known{return false}
        tupleHashes=append(tupleHashes,h);return true
    }){return 0,false}
    return scalavalue.ScalaMapValueHash(tupleHashes),true
}
func sourceVectorDomainTypeHash(x *DomainType)(uint32,bool){
    if !scopedSourceVectorDomainTypeKnown(x){return 0,false}
    o:=x.sourceVectorDomainType
    name,known:=scalavalue.ScalaUTF16StringHash(o.name);if !known{return 0,false}
    h,known:=sourceDomainTypeMapNHash(o.partial);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DomainType",name,h)
}
