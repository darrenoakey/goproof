// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra InterfaceEncoding.scala:633–641. Actual source edge and
// node producers; no graph traversal or family publication here.
package interfaces

import (
    "unicode/utf8"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    gutil "gobra-direct/util"
)

type scopedFamilyImplProxyPair struct{
    impl in.Type
    proxy in.PredicateProxy
}

type scopedFamilyEdge struct{
    left,right in.PredicateProxy
}
func scopedFamilyEdgeHash(e *scopedFamilyEdge)(uint32,bool){
    if e==nil{return 0,false}
    l,known:=in.ScopedSourceInternalProxyHash(e.left);if !known{return 0,false}
    r,known:=in.ScopedSourceInternalProxyHash(e.right);if !known{return 0,false}
    return gutil.ScalaCaseClassValueHash("Tuple2",l,r)
}
func scopedFamilyEdgeEqual(a,b *scopedFamilyEdge)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,known:=in.ScopedSourceInternalProxyEqual(a.left,b.left)
    if !known||!same{return same,known}
    return in.ScopedSourceInternalProxyEqual(a.right,b.right)
}

func scopedFamilyEdgeOrder()(*scalasorted.Ops[*scopedFamilyEdge],bool){
    // Implicit Ordering.Tuple2 of the two fresh ordered Proxy domains;
    // Tuple2Ordering.compare first compares _1, then _2 only on zero.
    return scalasorted.NewOps(
        func(a,b *scopedFamilyEdge)(bool,bool){return a==b,true},
        func(a,b *scopedFamilyEdge)(int,bool){
            if a==nil||b==nil{return 0,false}
            n,known:=in.ScopedSourceInternalProxyCompare(a.left,b.left)
            if !known||n!=0{return n,known}
            return in.ScopedSourceInternalProxyCompare(a.right,b.right)
        })
}

type scopedFamilyGraphInputs struct{
    interfaceNodes scalachamp.Set[*scopedFamilyInterfaceNode]
    nodes scalachamp.Set[in.PredicateProxy]
    graphEdges scalachamp.Set[*scopedFamilyEdge]
    proxyOps *scalachamp.Ops[in.PredicateProxy]
}

// A single source-table invocation produces all three retained collections.
// Source Set[MPredicateProxy] widens to Set[PredicateProxy] at ++; using
// the common exact proxy law for that source subtype does not recreate
// elements or rebuild a hidden copy of the left Set.
func scopedFamilyGraphInput(table *in.LookupTable)(scopedFamilyGraphInputs,bool){
    var zero scopedFamilyGraphInputs
    itfNodes,known:=scopedFamilyInterfaceNodes(table)
    if !known{return zero,false}
    edgeOps,known:=scalachamp.NewOps(scopedFamilyEdgeHash,scopedFamilyEdgeEqual,
        func(a,b *scopedFamilyEdge)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
    if !known{return zero,false}
    edges,known:=scalachamp.FlatMap(itfNodes,edgeOps,func(node *scopedFamilyInterfaceNode)(scalachamp.Batch[*scopedFamilyEdge],bool){
        var failed scalachamp.Batch[*scopedFamilyEdge]
        // Scala 2.13 for-comprehension value definition:
        // impls.map { impl => val implProxy=lookup(...); (impl,implProxy) }
        //   .map { case (impl,implProxy) => (itfProxy,implProxy) }
        // Two real SortedSet builders, not a fused iteration or a hash Set.
        firstOrder,known:=scalasorted.NewOps(
            func(a,b *scopedFamilyImplProxyPair)(bool,bool){return a==b,true},
            func(a,b *scopedFamilyImplProxyPair)(int,bool){
                if a==nil||b==nil{return 0,false}
                n,known:=in.SourceInternalTypeCompare(a.impl,b.impl)
                if !known||n!=0{return n,known}
                return in.ScopedSourceInternalProxyCompare(a.proxy,b.proxy)
            })
        if !known{return failed,false}
        first,known:=scalasorted.NewBuilder(firstOrder)
        if !known||!node.impls.Each(func(impl in.Type)bool{
            proxy,found:=table.LookupImplementationPredicate(impl,node.itf,node.proxy.Name)
            if !found{
                // Source only renders the actual missing operand, after
                // lookup failure. Do not let fmt catch a String panic.
                if !utf8.ValidString(node.proxy.Name){return false}
                rendered:=impl.String()
                if !utf8.ValidString(rendered){return false}
                gutil.Violation("Did not find predicate "+node.proxy.Name+" for type "+rendered+".")
            }
            return first.Add(&scopedFamilyImplProxyPair{impl,proxy})
        }){return failed,false}
        implPairs,known:=first.Result()
        if !known{return failed,false}
        order,known:=scopedFamilyEdgeOrder()
        if !known{return failed,false}
        second,known:=scalasorted.NewBuilder(order)
        if !known||!implPairs.Each(func(p *scopedFamilyImplProxyPair)bool{
            return second.Add(&scopedFamilyEdge{node.proxy,p.proxy})
        }){return failed,false}
        result,known:=second.Result()
        if !known{return failed,false}
        values,known:=result.Elements()
        if !known{return failed,false}
        return scalachamp.Values(values),true
    })
    if !known{return zero,false}
    proxyOps,known:=scalachamp.NewOps(
        func(p in.PredicateProxy)(uint32,bool){return in.ScopedSourceInternalProxyHash(p)},
        func(a,b in.PredicateProxy)(bool,bool){return in.ScopedSourceInternalProxyEqual(a,b)},
        func(a,b in.PredicateProxy)(bool,bool){return in.ScopedSourceInternalProxySame(a,b)})
    if !known{return zero,false}
    left,known:=scalachamp.NewBuilder(proxyOps,itfNodes.Factory())
    if !known||!itfNodes.Each(func(n *scopedFamilyInterfaceNode)bool{return left.Add(n.proxy)}){return zero,false}
    right,known:=scalachamp.NewBuilder(proxyOps,edges.Factory())
    if !known||!edges.Each(func(e *scopedFamilyEdge)bool{return right.Add(e.right)}){return zero,false}
    nodes,_,known:=scalachamp.Concat(left.Result(),right.Result())
    if !known{return zero,false}
    graphEdges,known:=scalachamp.FlatMap(edges,edgeOps,func(e *scopedFamilyEdge)(scalachamp.Batch[*scopedFamilyEdge],bool){
        // Each source Vector callback allocates two new Tuple2 products,
        // including the forward orientation; never retain the old edge.
        return scalachamp.Values([]*scopedFamilyEdge{{e.left,e.right},{e.right,e.left}}),true
    })
    if !known{return zero,false}
    return scopedFamilyGraphInputs{itfNodes,nodes,graphEdges,proxyOps},true
}
