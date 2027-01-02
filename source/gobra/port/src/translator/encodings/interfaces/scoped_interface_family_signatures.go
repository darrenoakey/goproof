// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra InterfaceEncoding.scala:643–651. Actual complete selected
// family tuple producer, before the source encoder's cache publication.
package interfaces

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/translator/context"
    gutil "gobra-direct/util"
    "unicode/utf8"
)

// Source nested Tuple2(String,Vector[Type]), then the outer Tuple2(Int,
// signature). The vector is freshly built by the actual args.map,
// structurally compared/hashed by its source elements; it is not a
// claimed general native Vector occurrence carrier.
type scopedFamilySignature struct{ name string; argTypes []in.Type }
type scopedFamilySignaturePair struct{ id int32; signature *scopedFamilySignature }
func scopedFamilySignaturePairHash(p *scopedFamilySignaturePair)(uint32,bool){
    if p==nil||p.signature==nil{return 0,false}
    name,known:=gutil.ScalaUTF16StringHash(p.signature.name)
    if !known{return 0,false}
    hashes:=make([]uint32,0,len(p.signature.argTypes))
    for _,t:=range p.signature.argTypes{
        h,known:=in.ScopedSourceInternalTypeHash(t)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    sig,known:=gutil.ScalaCaseClassValueHash("Tuple2",name,gutil.ScalaVectorValueHash(hashes))
    if !known{return 0,false}
    return gutil.ScalaCaseClassValueHash("Tuple2",uint32(p.id),sig)
}
func scopedFamilySignaturePairEqual(a,b *scopedFamilySignaturePair)(bool,bool){
    if a==nil||b==nil||a.signature==nil||b.signature==nil{return false,false}
    if a==b{return true,true}
    if a.id!=b.id{return false,true}
    if a.signature==b.signature{return true,true}
    l,r:=a.signature,b.signature
    if !utf8.ValidString(l.name)||!utf8.ValidString(r.name){return false,false}
    if l.name!=r.name||len(l.argTypes)!=len(r.argTypes){return false,true}
    for i,x:=range l.argTypes{
        same,known:=in.ScopedSourceInternalTypeEqual(x,r.argTypes[i])
        if !known||!same{return same,known}
    }
    return true,true
}
type scopedFamilyTuple struct{
    nodesID scalachamp.Map[in.PredicateProxy,int32]
    sortedFamilies scalachamp.Map[int32,scalasorted.Set[in.PredicateProxy]]
    signatures scalachamp.Map[int32,*scopedFamilySignature]
}

// Source predicateFamilyTupleRes.getOrElse body. The caller must retain
// one successful complete result at its actual encoder instance, not a
// table-global cache. A context lookup here is the actual one including
// built-in MPredicate conversion, not a projected table-member fallback.
func computeScopedFamilyTuple(ctx context.Context)(*scopedFamilyTuple,bool){
    table:=ctx.Table()
    input,known:=scopedFamilyGraphInput(&table)
    if !known{return nil,false}
    connected,known:=scopedFamilyConnected(input)
    if !known{return nil,false}
    pairOps,known:=scalachamp.NewOps(scopedFamilySignaturePairHash,scopedFamilySignaturePairEqual,
        func(a,b *scopedFamilySignaturePair)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
    if !known{return nil,false}
    pairs,known:=scalachamp.NewBuilder(pairOps,input.interfaceNodes.Factory())
    if !known||!input.interfaceNodes.Each(func(node *scopedFamilyInterfaceNode)bool{
        // Scala tuple argument evaluation is left-to-right: nodesId.apply
        // precedes proxy name and context lookup/args.map.
        id,found,known:=connected.nodesID.Get(node.proxy)
        if !known||!found{return false}
        name:=node.proxy.Name
        args:=ctx.LookupMPredicate(node.proxy).Args
        types:=make([]in.Type,0,len(args))
        for _,arg:=range args{types=append(types,arg.GetTyp())}
        return pairs.Add(&scopedFamilySignaturePair{id,&scopedFamilySignature{name,types}})
    }){return nil,false}
    sigOps,known:=scalachamp.NewMapOps(connected.intOps,
        func(a,b *scopedFamilySignature)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
    if !known{return nil,false}
    signatures,known:=scalachamp.NewMapBuilder(sigOps,scalachamp.SmallMapFactory)
    if !known||!pairs.Result().Each(func(p *scopedFamilySignaturePair)bool{
        // Actual generic Set.toMap builder replacement of a repeated
        // component id follows the resulting Set's own iterator order.
        return signatures.Add(p.id,p.signature)
    }){return nil,false}
    sortedOps,known:=scalachamp.NewMapOps(connected.intOps,scalasorted.SameReference[in.PredicateProxy])
    if !known{return nil,false}
    // Source Map.map uses the receiver's actual mapFactory, not the
    // generic toMap factory and not a shape-preserving transform.
    sorted,known:=scalachamp.NewMapBuilder(sortedOps,connected.families.Factory())
    if !known||!connected.families.Each(func(e scalachamp.MapEntry[int32,scalachamp.Set[in.PredicateProxy]])bool{
        order,known:=scalasorted.NewOps(
            func(a,b in.PredicateProxy)(bool,bool){return in.ScopedSourceInternalProxySame(a,b)},
            func(a,b in.PredicateProxy)(int,bool){return in.ScopedSourceInternalProxyCompare(a,b)})
        if !known{return false}
        var proxies []in.PredicateProxy
        if !e.Value.Each(func(p in.PredicateProxy)bool{proxies=append(proxies,p);return true}){return false}
        // SortedSet(proxies.toSeq:_*) uses its factory iterator path,
        // not mutable TreeSet.newBuilder and not a native sort.
        set,known:=scalasorted.FromSeq(proxies,order)
        return known&&sorted.Add(e.Key,set)
    }){return nil,false}
    return &scopedFamilyTuple{connected.nodesID,sorted.Result(),signatures.Result()},true
}
