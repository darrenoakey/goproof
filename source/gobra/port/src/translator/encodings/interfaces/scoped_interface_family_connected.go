// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra util/Algorithms.scala:37–63, actual connected invocation
// from InterfaceEncoding.scala:643. Dormant selected predicate-proxy
// source domain, not the ordinary native graph or a union-find substitute.
package interfaces

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    gutil "gobra-direct/util"
)

type scopedFamilyIndexedProxy struct{ proxy in.PredicateProxy; index int32 }
type scopedFamilyIndexEdge struct{ left,right int32 }

func scopedFamilyIndexedProxyOps()(*scalachamp.Ops[*scopedFamilyIndexedProxy],bool){
    return scalachamp.NewOps(
        func(p *scopedFamilyIndexedProxy)(uint32,bool){
            if p==nil{return 0,false}
            h,known:=in.ScopedSourceInternalProxyHash(p.proxy);if !known{return 0,false}
            return gutil.ScalaCaseClassValueHash("Tuple2",h,uint32(p.index))
        },
        func(a,b *scopedFamilyIndexedProxy)(bool,bool){
            if a==nil||b==nil{return false,false}
            if a==b{return true,true}
            // Generic Tuple2, not a specialized primitive-first case class.
            same,known:=in.ScopedSourceInternalProxyEqual(a.proxy,b.proxy)
            if !known||!same{return same,known}
            return a.index==b.index,true
        },
        func(a,b *scopedFamilyIndexedProxy)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
}
func scopedFamilyIndexEdgeOps()(*scalachamp.Ops[*scopedFamilyIndexEdge],bool){
    return scalachamp.NewOps(
        func(p *scopedFamilyIndexEdge)(uint32,bool){
            if p==nil{return 0,false}
            return gutil.ScalaCaseClassValueHash("Tuple2",uint32(p.left),uint32(p.right))
        },
        func(a,b *scopedFamilyIndexEdge)(bool,bool){
            if a==nil||b==nil{return false,false}
            return a.left==b.left&&a.right==b.right,true
        },
        func(a,b *scopedFamilyIndexEdge)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
}
type scopedFamilyConnectedResult struct{
    nodesID scalachamp.Map[in.PredicateProxy,int32]
    families scalachamp.Map[int32,scalachamp.Set[in.PredicateProxy]]
    intOps *scalachamp.Ops[int32]
}

func scopedFamilyConnected(input scopedFamilyGraphInputs)(scopedFamilyConnectedResult,bool){
    var zero scopedFamilyConnectedResult
    // The selected source collection has unique structural Proxy keys
    // and a JVM Int-sized collection domain.
    if !input.nodes.Valid()||!input.graphEdges.Valid()||int64(input.nodes.Len())>int64(1<<31-1){return zero,false}
    indexedOps,known:=scopedFamilyIndexedProxyOps()
    if !known{return zero,false}
    indexed,known:=scalachamp.NewBuilder(indexedOps,input.nodes.Factory())
    if !known{return zero,false}
    var i int32
    if !input.nodes.Each(func(p in.PredicateProxy)bool{
        pair:=&scopedFamilyIndexedProxy{p,i};i++
        return indexed.Add(pair)
    }){return zero,false}
    // zipWithIndex is a Set producer, so toMap traverses that resulting
    // Set, not the original nodes ordering. Value identity for boxed Int
    // is unadmitted, but source keys are distinct at this builder boundary.
    idxOps,known:=scalachamp.NewMapOps(input.proxyOps,func(a,b int32)(bool,bool){return false,false})
    if !known{return zero,false}
    idxBuilder,known:=scalachamp.NewMapBuilder(idxOps,scalachamp.SmallMapFactory)
    if !known||!indexed.Result().Each(func(p *scopedFamilyIndexedProxy)bool{return idxBuilder.Add(p.proxy,p.index)}){return zero,false}
    idx:=idxBuilder.Result()
    n:=idx.Len()
    lookupIndex:=func(p in.PredicateProxy)(int32,bool){
        v,found,known:=idx.Get(p);return v,found&&known
    }
    indexEdgeOps,known:=scopedFamilyIndexEdgeOps()
    if !known{return zero,false}
    edges,known:=scalachamp.NewBuilder(indexEdgeOps,input.graphEdges.Factory())
    if !known||!input.graphEdges.Each(func(e *scopedFamilyEdge)bool{
        l,known:=lookupIndex(e.left);if !known{return false}
        r,known:=lookupIndex(e.right);if !known{return false}
        return edges.Add(&scopedFamilyIndexEdge{l,r})
    }){return zero,false}
    intOps,known:=scalachamp.NewOps(
        func(v int32)(uint32,bool){return uint32(v),true},
        func(a,b int32)(bool,bool){return a==b,true},
        // No fabricated Java boxed Integer reference identity.
        func(a,b int32)(bool,bool){return false,false})
    if !known{return zero,false}
    graphOps,known:=scalachamp.NewMapOps(intOps,func(a,b scalachamp.Set[int32])(bool,bool){return false,false})
    if !known{return zero,false}
    // Source groupMap uses distinct final keys; the value-reference law
    // is not demanded. Retain the actual per-group Set builder factory.
    graph,known:=scalachamp.GroupMapSet(edges.Result(),graphOps,intOps,
        func(p *scopedFamilyIndexEdge)(int32,bool){return p.left,true},
        func(p *scopedFamilyIndexEdge)(int32,bool){return p.right,true})
    if !known{return zero,false}

    // Scala dfs(List.tabulate(n)(i => (i,i)), Array.fill(n)(-1)).
    // Native stack's last element is the source List head. Source
    // foldLeft prepends each successor in its actual Set iterator order.
    stack:=make([]scopedFamilyIndexEdge,0,n)
    for i:=n-1;i>=0;i--{stack=append(stack,scopedFamilyIndexEdge{int32(i),int32(i)})}
    ids:=make([]int32,n)
    for i:=range ids{ids[i]=-1}
    for len(stack)>0{
        top:=stack[len(stack)-1];stack=stack[:len(stack)-1]
        node,id:=top.left,top.right
        if node<0||int64(node)>=int64(n){return zero,false}
        if ids[node]>=0{continue}
        successors,found,known:=graph.Get(node)
        if !known{return zero,false}
        if !found{
            successors,known=scalachamp.Empty(intOps,scalachamp.SetFactory)
            if !known{return zero,false}
        }
        if !successors.Each(func(x int32)bool{
            stack=append(stack,scopedFamilyIndexEdge{x,id});return true
        }){return zero,false}
        // Source Array.updated constructs a fresh array before next dfs.
        nextIDs:=append([]int32(nil),ids...)
        nextIDs[node]=id
        ids=nextIDs
    }
    idAt:=func(i int32)(int32,bool){
        if i<0||int64(i)>=int64(n){return 0,false}
        return ids[i],true
    }
    nodesID,known:=scalachamp.MapValuesViewToMap(idx,idAt)
    if !known{return zero,false}
    // idx.toSet[T,Int] uses generic Set factory and actual Map iterator
    // entry Tuple2 occurrences, distinct from zipWithIndex's old tuples.
    pairs,known:=scalachamp.NewBuilder(indexedOps,scalachamp.SetFactory)
    if !known||!idx.Each(func(e scalachamp.MapEntry[in.PredicateProxy,int32])bool{
        return pairs.Add(&scopedFamilyIndexedProxy{e.Key,e.Value})
    }){return zero,false}
    familiesOps,known:=scalachamp.NewMapOps(intOps,func(a,b scalachamp.Set[in.PredicateProxy])(bool,bool){return false,false})
    if !known{return zero,false}
    families,known:=scalachamp.GroupMapSet(pairs.Result(),familiesOps,input.proxyOps,
        func(p *scopedFamilyIndexedProxy)(int32,bool){return idAt(p.index)},
        func(p *scopedFamilyIndexedProxy)(in.PredicateProxy,bool){return p.proxy,true})
    if !known{return zero,false}
    return scopedFamilyConnectedResult{nodesID,families,intOps},true
}
