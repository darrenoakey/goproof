// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.scala134 seenGroundDFAs Tuple3 key law.
package silver
import("unicode/utf8";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")
type sourceDomainGroundAppKey struct{name,domain string;types sourceDomainGroundAppMap}
func sourceDomainGroundAppKeyKnown(key *sourceDomainGroundAppKey)bool{
    if key==nil||!utf8.ValidString(key.name)||!utf8.ValidString(key.domain){return false}
    _,k:=key.types.values();return k
}
func sourceDomainGroundMapSame(a,b sourceDomainGroundAppMap)bool{
    if a.zero.known(){return b.zero.known()||b.many.known()&&b.many.owner.empty==scopedSourceDomainMap0}
    if b.zero.known(){return a.many.known()&&a.many.owner.empty==scopedSourceDomainMap0}
    if a.one.known()&&b.one.known(){return a.one.owner==b.one.owner}
    if a.many.known()&&b.many.known(){return a.many.owner==b.many.owner||a.many.owner.empty!=nil&&a.many.owner.empty==b.many.owner.empty}
    return false
}
func sourceDomainGroundMapEqual(a,b sourceDomainGroundAppMap)(bool,bool){
    x,k:=a.values();if !k{return false,false};y,k:=b.values();if !k{return false,false}
    if sourceDomainGroundMapSame(a,b){return true,true}
    if x.Len()!=y.Len(){return false,true}
    if x.Factory()==scalachamp.HashMapFactory&&y.Factory()==scalachamp.HashMapFactory{
        if !a.many.known()||!b.many.known(){return false,false};return sourceDomainTypeMapNEqual(a.many,b.many,SourceTypeEqual)
    }
    // Original collection.Map.equals mixed or compact left forall.
    // Map0–4 actual override constructs each fresh tuple directly
    // before predicate, no iterator. HashMap mixed left uses iterator.
    compare:=func(pair *scalachamp.SourceMapPair[*TypeVar,Type])(bool,bool){
        value,found,k:=y.Get(pair.Key);if !k||!found{return false,k}
        return SourceTypeEqual(value,pair.Value)
    }
    if x.Factory()==scalachamp.SmallMapFactory{
        same,known:=true,true
        if !x.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{same,known=compare(&scalachamp.SourceMapPair[*TypeVar,Type]{Key:e.Key,Value:e.Value});return same&&known}){return same,known}
        return same,known
    }
    it,k:=scalachamp.NewSourceMapPairIterator(x);if !k{return false,false}
    for{
        more,k:=it.HasNext();if !k{return false,false};if !more{return true,true}
        pair,k:=it.Next();if !k||pair==nil{return false,false}
        same,k:=compare(pair);if !k||!same{return same,k}
    }
}
func sourceDomainGroundMapHash(m sourceDomainGroundAppMap)(uint32,bool){
    v,k:=m.values();if !k{return 0,false}
    var hashes []uint32
    // Original compact Map hashes key anew; HashMap's cached original
    // key hash and reverse tuple-hash traversal in approved lower.
    if !scalachamp.SourceMapEachForHash(v,func(h uint32,t Type)bool{
        th,k:=SourceTypeHash(t);if !k{return false}
        pair,k:=scalavalue.ScalaCaseClassValueHash("Tuple2",h,th);if !k{return false};hashes=append(hashes,pair);return true
    }){return 0,false}
    return scalavalue.ScalaMapValueHash(hashes),true
}
func sourceDomainGroundAppKeyHash(x *sourceDomainGroundAppKey)(uint32,bool){
    if !sourceDomainGroundAppKeyKnown(x){return 0,false}
    a,k:=scalavalue.ScalaUTF16StringHash(x.name);if !k{return 0,false}
    b,k:=scalavalue.ScalaUTF16StringHash(x.domain);if !k{return 0,false}
    c,k:=sourceDomainGroundMapHash(x.types);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Tuple3",a,b,c)
}
func sourceDomainGroundAppKeyEqual(a,b *sourceDomainGroundAppKey)(bool,bool){
    if !sourceDomainGroundAppKeyKnown(a)||!sourceDomainGroundAppKeyKnown(b){return false,false};if a==b{return true,true}
    same,k:=SourceCauseStringEqual(a.name,b.name);if !k||!same{return same,k}
    same,k=SourceCauseStringEqual(a.domain,b.domain);if !k||!same{return same,k}
    return sourceDomainGroundMapEqual(a.types,b.types)
}
func sourceDomainGroundAppKeyOps()(*scalachamp.Ops[*sourceDomainGroundAppKey],bool){
    return scalachamp.NewOps(sourceDomainGroundAppKeyHash,sourceDomainGroundAppKeyEqual,func(a,b *sourceDomainGroundAppKey)(bool,bool){return a==b,sourceDomainGroundAppKeyKnown(a)&&sourceDomainGroundAppKeyKnown(b)})
}
func sourceDomainGroundAppMakeKey(x *DomainFuncApp)(*sourceDomainGroundAppKey,bool){
    if !sourcePureFunctionNodeOwned(x){return nil,false}
    name,domain:=x.Funcname(),x.DomainName();m,k:=sourceDomainGroundAppMapOf(x);if !k{return nil,false}
    key:=&sourceDomainGroundAppKey{name,domain,m};return key,sourceDomainGroundAppKeyKnown(key)
}
