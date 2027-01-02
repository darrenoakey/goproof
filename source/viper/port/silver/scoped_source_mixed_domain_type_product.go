// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Type.scala22–35/152 actual mixed retained source DomainType
// primary field Map equality (params not product), and full-map subtype.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption")
type sourceMixedDomainMap struct{
    empty *scopedSourceDomainMap0Cell
    one *sourceDomainTypeMap1
    many ScopedSourceDomainTypeMapN
}
func sourceDomainTypeFamily(x *DomainType)int{
    if scopedSourceEmptyDomainTypeKnown(x){return 1}
    if scopedSourceDomainTypeKnown(x){return 2}
    if scopedSourceVectorDomainTypeKnown(x){return 3}
    if scopedSourceListDomainTypeKnown(x){return 4}
    return 0
}
func sourceMixedDomainTypes(a,b *DomainType)bool{
    x,y:=sourceDomainTypeFamily(a),sourceDomainTypeFamily(b)
    return x!=0&&y!=0&&x!=y
}
func sourceMixedDomainMapOf(x *DomainType,full bool)(sourceMixedDomainMap,bool){
    var no sourceMixedDomainMap
    switch sourceDomainTypeFamily(x){
    case 1:
        o:=x.sourceEmptyDomainType
        m:=o.partial;if full{m=o.full}
        return sourceMixedDomainMap{empty:m.source},m.known()
    case 2:
        o:=x.sourceDomainType
        m:=o.partial;if full{m=o.full}
        return sourceMixedDomainMap{one:m},sourceDomainTypeMap1Known(m)
    case 3:
        o:=x.sourceVectorDomainType
        m:=o.partial;if full{m=o.full}
        return sourceMixedDomainMap{many:m},m.known()
    case 4:
        o:=x.sourceListDomainType
        m:=o.partial;if full{m=o.full}
        return sourceMixedDomainMap{many:m},m.known()
    }
    return no,false
}
func(m sourceMixedDomainMap)len()int{
    if m.empty!=nil{return 0}
    if m.one!=nil{return 1}
    return m.many.owner.source.Len()
}
func(m sourceMixedDomainMap)get(key *TypeVar)(Type,bool,bool){
    if m.empty!=nil{return nil,false,true}
    if m.one!=nil{return m.one.value.Get(key)}
    return m.many.owner.source.Get(key)
}
func(m sourceMixedDomainMap)each(f func(*TypeVar,Type)bool)bool{
    if m.empty!=nil{return true}
    if m.one!=nil{return f(m.one.pair.key,m.one.pair.value)}
    return m.many.owner.source.Each(func(p scalachamp.MapEntry[*TypeVar,Type])bool{return f(p.Key,p.Value)})
}
// Original Map.DefaultSentinelFn has one stable inaccessible sentinel;
// only the missing-value by-name default demands it, never a source Some.
type sourceMixedMapDefaultSentinel struct{nonzero byte}
var sourceMixedMapSentinel=&sourceMixedMapDefaultSentinel{1}
func sourceMixedMapDefaultSentinelFn()any{return sourceMixedMapSentinel}
func(m sourceMixedDomainMap)getOrElse(key *TypeVar,defaultValue func()any)(any,bool){
    v,found,k:=m.get(key);if !k{return nil,false}
    if found{return v,true}
    return defaultValue(),true
}
func sourceMixedDomainMapEqual(a,b sourceMixedDomainMap,eq func(Type,Type)(bool,bool))(bool,bool){
    if a.many.known()&&b.many.known(){return sourceDomainTypeMapNEqual(a.many,b.many,eq)}
    if a.len()!=b.len(){return false,true}
    if a.len()==0{return true,true} // actual canonical Map0, retained owner
    // At least one side is original Map1, so actual generic Map.equals
    // rather than HashMap/HashMap root comparison. No rehash/conversion.
    same,known:=true,true
    completed:=a.each(func(key *TypeVar,left Type)bool{
        // Actual forall receives a fresh Tuple2 prior to right lookup.
        p:=NewScopedSourceTypeBinding(key,left)
        value,k:=b.getOrElse(p.key,sourceMixedMapDefaultSentinelFn);if !k{known=false;return false}
        if value==sourceMixedMapSentinel{same=false;return false}
        right,ok:=value.(Type);if !ok{known=false;return false}
        same,known=eq(right,p.value)
        return same&&known
    })
    if !known||(!completed&&same){return false,false};return same,true
}
func sourceMixedDomainEqual(a,b *DomainType,eq func(Type,Type)(bool,bool))(bool,bool){
    if !sourceMixedDomainTypes(a,b)||eq==nil{return false,false}
    same,k:=SourceCauseStringEqual(a.DomainName(),b.DomainName());if !k||!same{return same,k}
    x,xk:=sourceMixedDomainMapOf(a,false);y,yk:=sourceMixedDomainMapOf(b,false);if !xk||!yk{return false,false}
    return sourceMixedDomainMapEqual(x,y,eq)
}
func sourceMixedDomainSubtype(a,b *DomainType)(bool,bool){
    if !sourceMixedDomainTypes(a,b){return false,false}
    same,k:=SourceCauseStringEqual(a.DomainName(),b.DomainName());if !k||!same{return same,k}
    x,xk:=sourceMixedDomainMapOf(a,true);y,yk:=sourceMixedDomainMapOf(b,true);if !xk||!yk{return false,false}
    // Original full Map.forall (no length equality premise). Each
    // actual binding fresh tuple then right get Some/None and subtype.
    answer,known:=true,true
    completed:=x.each(func(key *TypeVar,left Type)bool{
        p:=NewScopedSourceTypeBinding(key,left)
        value,found,k:=y.get(p.key);if !k{known=false;return false}
        opt:=sourceoption.None[Type]();if found{opt=sourceoption.Some(value)}
        if opt.IsEmpty(){answer=false;return false}
        answer,known=sourceSingletonDomainSubtype(p.value,opt.Get())
        return answer&&known
    })
    if !known||(!completed&&answer){return false,false};return answer,true
}
