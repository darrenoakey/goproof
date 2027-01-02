// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Desugar.scala:145–176 computeMemberProxies; Scala 2.13.18 immutable Set,
// Tuple2, MurmurHash3, source Ordered Proxy and TreeSet.
// Private dormant source body; actual local/global declaration map
// producers and final LookupTable ownership remain separate.
package desugar

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/util"
)

// Aliases retain the same actual Tuple2 object and source Map; no
// re-keying, value widening or rebuild at the internal LookupTable seam.
type scopedDefinedTypeKey = in.SourceDefinedTypeKey
type scopedDefinedTypeMap = in.SourceDefinedTypeMap

type scopedMemberProxyPair struct {
    key in.Type
    proxies scalasorted.Set[in.MemberProxy]
}
type scopedMemberProxiesMap = in.SourceMemberProxiesMap

func scopedMemberProxyPairHash(p *scopedMemberProxyPair)(uint32,bool){
    if p==nil||!p.proxies.Valid(){return 0,false}
    a,ok:=in.ScopedSourceInternalTypeHash(p.key);if !ok{return 0,false}
    hashes:=make([]uint32,0,p.proxies.Len())
    if !p.proxies.Each(func(m in.MemberProxy)bool{
        h,known:=in.ScopedSourceInternalProxyHash(m);if !known{return false}
        hashes=append(hashes,h);return true
    }){return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",a,util.ScalaSetValueHash(hashes))
}
func scopedMemberProxyPairEqual(a,b *scopedMemberProxyPair)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,known:=in.ScopedSourceInternalTypeEqual(a.key,b.key)
    if !known||!same{return same,known}
    // Each source keys.map result constructs its own SortedSet with a
    // fresh implicit Ordering. Even an equal distinct tuple uses the
    // distinct-order TreeSet equality path, not sorted representative ==.
    return scalasorted.EqualIndependentOrdering(a.proxies,b.proxies)
}

func scopedUnderlyingMemberReceiver(key in.Type,defined scopedDefinedTypeMap)(in.Type,bool){
    // Source underlyingItf tail recursion, get(...)=None returns None;
    // the outer getOrElse(key) retains the original queried root.
    for current:=key;;{
        switch t:=current.(type){
        case *in.InterfaceT:
            return t,true
        case *in.DefinedT:
            next,found,known:=defined.Get(&scopedDefinedTypeKey{Name:t.Name,Addressability:t.GetAddressability()})
            if !known{return nil,false}
            if !found{return key,true}
            current=next
        default:return key,true
        }
    }
}

// Exact source input sequence is combinedMethods.values ++
// combinedMPredicates.values (or the local dMembers ++ additionalMembers).
// Its producer must supply that actual retained order, not ordinary maps.
func scopedComputeMemberProxies(decls []in.Member,itfImpls scopedLoweredInterfaceMap,
    defined scopedDefinedTypeMap,
) (scopedMemberProxiesMap,bool){
    var zero scopedMemberProxiesMap
    if !defined.Valid(){return zero,false}
    keys,ok:=scopedComputeMemberProxyKeys(itfImpls)
    if !ok{return zero,false}
    pairsOps,ok:=scalachamp.NewOps(scopedMemberProxyPairHash,scopedMemberProxyPairEqual,
        func(a,b *scopedMemberProxyPair)(bool,bool){
            if a==nil||b==nil{return false,false};return a==b,true
        })
    if !ok{return zero,false}
    // Actual keys.map retains its dynamic Set factory.
    pairs,ok:=scalachamp.NewBuilder(pairsOps,keys.Factory())
    if !ok{return zero,false}
    if !keys.Each(func(key in.Type)bool{
        recv,ok:=scopedUnderlyingMemberReceiver(key,defined)
        if !ok{return false}
        var collected []in.MemberProxy
        for _,member:=range decls{
            var proxy in.MemberProxy
            var typ in.Type
            switch m:=member.(type){
            case *in.Method:typ,proxy=m.Receiver.Typ,m.Name
            case *in.PureMethod:typ,proxy=m.Receiver.Typ,m.Name
            case *in.MPredicate:typ,proxy=m.Receiver.Typ,m.Name
            default:continue
            }
            // Source collect guard compares actual receiver Type product.
            same,known:=in.ScopedSourceInternalTypeEqual(typ,recv)
            if !known{return false}
            if same{collected=append(collected,proxy)}
        }
        // Complete the collect before fresh SortedSet construction. The
        // source ordering is Proxy.compare (uniqueName for MemberProxy).
        ordering,ok:=scalasorted.NewOps(
            func(a,b in.MemberProxy)(bool,bool){return in.ScopedSourceInternalProxySame(a,b)},
            func(a,b in.MemberProxy)(int,bool){return in.ScopedSourceInternalProxyCompare(a,b)})
        if !ok{return false}
        members,ok:=scalasorted.FromSeq(collected,ordering)
        if !ok{return false}
        // The source key -> SortedSet allocates one new Tuple2.
        return pairs.Add(&scopedMemberProxyPair{key,members})
    }){return zero,false}

    // Source pairs.toMap: actual resulting Set iterator, then immutable
    // Map.from/MapBuilder, not keys' order nor the pairs factory.
    mapOps:=in.SourceMemberProxiesMapOps()
    result,ok:=scalachamp.NewMapBuilder(mapOps,scalachamp.SmallMapFactory)
    if !ok{return zero,false}
    if !pairs.Result().Each(func(pair *scopedMemberProxyPair)bool{return result.Add(pair.key,pair.proxies)}){return zero,false}
    return result.Result(),true
}
