// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala152–161,185–188 actual selected one-parameter DomainType.
// Source immutable Map1/getOrElse and List.map/to(implicitly) builder;
// no arbitrary native Map or source TypeParam slice promotion.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceDomainTypeBinding struct{key *TypeVar;value Type}
type sourceDomainTypeMap1 struct{
    value scalachamp.Map[*TypeVar,Type]
    native rt.Map[*TypeVar,Type]
    pair *sourceDomainTypeBinding
}
type scopedSourceDomainTypeOwner struct{
    self *DomainType
    name string
    partial,full *sourceDomainTypeMap1
    params sourcewriterlist.List[*TypeVar]
    check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceDomainTypeMarked(x *DomainType)bool{return x!=nil&&x.sourceDomainType!=nil}
func sourceDomainTypeKeyKnown(v *TypeVar)bool{return v!=nil&&v.Self()==v&&utf8.ValidString(v.Name())}
func sourceDomainTypeMap1Build(p *sourceDomainTypeBinding)(*sourceDomainTypeMap1,bool){
    if p==nil||!sourceDomainTypeKeyKnown(p.key)||!sourcePureFunctionNodeOwned(p.value){return nil,false}
    keys,known:=sourceDomainTypeKeyOps()
    if !known{return nil,false}
    ops,known:=scalachamp.NewMapOps(keys,func(a,b Type)(bool,bool){return SourceTypeSame(a,b)})
    if !known{return nil,false}
    b,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !known||!b.Add(p.key,p.value){return nil,false}
    m:=b.Result()
    native:=rt.MapOf(rt.T2(p.key,p.value)) // compatibility projection only
    return &sourceDomainTypeMap1{value:m,native:native,pair:p},true
}
func sourceDomainTypeMap1Known(m *sourceDomainTypeMap1)bool{
    return m!=nil&&m.value.Valid()&&m.value.Len()==1&&m.pair!=nil&&sourceDomainTypeKeyKnown(m.pair.key)&&sourcePureFunctionNodeOwned(m.pair.value)
}
func sourceDomainTypeNew(name string,partial *sourceDomainTypeMap1,params sourcewriterlist.List[*TypeVar])(*DomainType,bool){
    if !sourceDomainTypeMap1Known(partial)||!params.Known()||params.Len()!=1{return nil,false}
    x:=&DomainType{domainName:name,partialTypVarsMap:partial.native,typeParameters:params.Values()}
    x.InitSelf(x)
    // Original complete strict typeParameters.map fresh actual tuples,
    // then independent Map builder; getOrElse fallback only if absent.
    known:=true
    pairs:=sourcewriterlist.Map(params,func(tp *TypeVar)*sourceDomainTypeBinding{
        if !sourceDomainTypeKeyKnown(tp){known=false;return nil}
        value,ok:=partial.value.GetOrElse(tp,func()(Type,bool){return tp,true})
        if !ok{known=false;return nil};return &sourceDomainTypeBinding{tp,value}
    })
    if !known{return nil,false}
    var full *sourceDomainTypeMap1
    pairs.Each(func(p *sourceDomainTypeBinding){full,known=sourceDomainTypeMap1Build(p)})
    if !known{return nil,false}
    x.typVarsMap=full.native
    x.sourceDomainType=&scopedSourceDomainTypeOwner{self:x,name:name,partial:partial,full:full,params:params}
    return x,scopedSourceDomainTypeKnown(x)
}
func NewScopedSourceSingletonDomainType(name string,k *TypeVar,v Type)(*DomainType,bool){
    // Original first-list Map(typeVar -> value) before second-list Seq.
    m,known:=sourceDomainTypeMap1Build(&sourceDomainTypeBinding{k,v});if !known{return nil,false}
    params:=sourcewriterlist.Literal(k)
    return sourceDomainTypeNew(name,m,params)
}
func NewScopedSourceSingletonDomainTypeOf(d *Domain,k *TypeVar,v Type)(*DomainType,bool){
    // Actual companion caller domain argument already demanded; map
    // literal before companion name and typVars getter. Same List owner.
    m,known:=sourceDomainTypeMap1Build(&sourceDomainTypeBinding{k,v});if !known{return nil,false}
    if d==nil{return nil,false}
    name:=d.Name()
    f,_,known:=scopedSourceDomainFields(d)
    if !known||!f.TypVars.list.Known(){return nil,false}
    return sourceDomainTypeNew(name,m,f.TypVars.list)
}
func scopedSourceDomainTypeKnown(x *DomainType)bool{
    if !ScopedSourceDomainTypeMarked(x)||x.Self()!=x||x.sourceVectorDomainType!=nil||x.sourceEmptyDomainType!=nil||x.sourceListDomainType!=nil{return false}
    o:=x.sourceDomainType
    return o.self==x&&o.name==x.domainName&&sourceDomainTypeMap1Known(o.partial)&&sourceDomainTypeMap1Known(o.full)&&o.partial.native==x.partialTypVarsMap&&o.full.native==x.typVarsMap&&sourceProgramListMatches(o.params,x.typeParameters)
}
func sourceDomainTypeEqual(a,b *DomainType)(bool,bool){
    if !scopedSourceDomainTypeKnown(a)||!scopedSourceDomainTypeKnown(b){return false,false}
    if a==b{return true,true}
    x,y:=a.sourceDomainType,b.sourceDomainType
    if !utf8.ValidString(x.name)||!utf8.ValidString(y.name){return false,false}
    if x.name!=y.name{return false,true}
    if x.partial==y.partial{return true,true}
    p:=x.partial.pair
    value,found,known:=y.partial.value.Get(p.key)
    if !known||!found{return false,known}
    // Actual Map.equals uses right lookup value == left value.
    return SourceTypeEqual(value,p.value)
}
func sourceDomainTypeHash(a *DomainType)(uint32,bool){
    if !scopedSourceDomainTypeKnown(a){return 0,false}
    o:=a.sourceDomainType
    name,known:=scalavalue.ScalaUTF16StringHash(o.name);if !known{return 0,false}
    p:=o.partial.pair
    k,known:=SourceTypeHash(p.key);if !known{return 0,false}
    v,known:=SourceTypeHash(p.value);if !known{return 0,false}
    h,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",k,v);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DomainType",name,scalavalue.ScalaMapValueHash([]uint32{h}))
}

func sourceDomainTypeKeyOps()(*scalachamp.Ops[*TypeVar],bool){
    return scalachamp.NewOps(func(v *TypeVar)(uint32,bool){
        if !sourceDomainTypeKeyKnown(v){return 0,false};return SourceTypeHash(v)
    },func(a,b *TypeVar)(bool,bool){
        if !sourceDomainTypeKeyKnown(a)||!sourceDomainTypeKeyKnown(b){return false,false}
        return SourceTypeEqual(a,b)
    },func(a,b *TypeVar)(bool,bool){return a==b,sourceDomainTypeKeyKnown(a)&&sourceDomainTypeKeyKnown(b)})
}
// Type.scala22–35 actual selected recursive subtype. For source
// DomainType concrete Map1 forall the callback receives a fresh
// binding tuple; right get yields fresh Some or canonical None.
func sourceSingletonDomainSubtype(a,b Type)(bool,bool){
    at,known:=SourceMeasureTypeTag(a);if !known{return false,false}
    bt,known:=SourceMeasureTypeTag(b);if !known{return false,false}
    if at=="DomainType"&&bt=="DomainType"{
        x,y:=a.(*DomainType),b.(*DomainType)
        if sourceMixedDomainTypes(x,y){return sourceMixedDomainSubtype(x,y)}
        if ScopedSourceListDomainTypeMarked(x)||ScopedSourceListDomainTypeMarked(y){return sourceListDomainTypeSubtype(x,y)}
        if ScopedSourceEmptyDomainTypeMarked(x)||ScopedSourceEmptyDomainTypeMarked(y){return sourceEmptyDomainTypeSubtype(x,y)}
        if ScopedSourceVectorDomainTypeMarked(x)||ScopedSourceVectorDomainTypeMarked(y){return sourceVectorDomainTypeSubtype(x,y)}
        if !scopedSourceDomainTypeKnown(x)||!scopedSourceDomainTypeKnown(y){return false,false}
        xo,yo:=x.sourceDomainType,y.sourceDomainType
        if !utf8.ValidString(xo.name)||!utf8.ValidString(yo.name){return false,false}
        if xo.name!=yo.name{return false,true}
        p:=&sourceDomainTypeBinding{xo.full.pair.key,xo.full.pair.value}
        t,found,known:=yo.full.value.Get(p.key)
        if !known{return false,false}
        opt:=sourceoption.None[Type]()
        if found{opt=sourceoption.Some(t)}
        if opt.IsEmpty(){return false,true};return sourceSingletonDomainSubtype(p.value,opt.Get())
    }
    if at=="Wand"&&bt=="Bool"{return true,true}
    return SourceTypeEqual(a,b)
}
type sourceDomainTypeKeySet struct{mapOwner *sourceDomainTypeMap1}
func sourceDomainTypeCheck(x *DomainType)[]*ConsistencyError{
    if !scopedSourceDomainTypeKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainType check owner"})}
    o:=x.sourceDomainType
    result,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        // Original typeParameters.toSet then typVarsMap.keys.toSet.
        keys,known:=sourceDomainTypeKeyOps();if !known{return nil,false}
        builder,known:=scalachamp.NewBuilder(keys,scalachamp.SetFactory);if !known{return nil,false}
        o.params.Each(func(v *TypeVar){if known{known=builder.Add(v)}})
        if !known{return nil,false}
        left:=builder.Result()
        // Immutable Map.keys creates actual new ImmutableKeySet;
        // its immutable Set.toSet retains same object.
        right:=&sourceDomainTypeKeySet{mapOwner:o.full}
        if left.Len()!=right.mapOwner.value.Len(){return nil,false}
        equal,known:=true,true
        completed:=left.Each(func(v *TypeVar)bool{equal,known=right.mapOwner.value.Contains(v);return equal&&known})
        // Selected actual constructor has precisely its own parameter
        // as full map key, hence inequality cannot be a valid owner.
        // The original failure message formatter outside this domain is held.
        if !completed||!equal||!known{return nil,false}
        o.check=sourcewriterlist.Nil[*ConsistencyError]()
        return o.check.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainType check equality"})};return result
}
