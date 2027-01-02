// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra InterfaceEncoding.scala:611–616. Dormant actual implemented
// interface predicate node producer; no native order approximation or
// family publication before the remaining source graph phases.
package interfaces

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    gutil "gobra-direct/util"
)

type scopedFamilyImplementationPair struct{
    itf *in.InterfaceT
    impls scalasorted.Set[in.Type]
}
type scopedFamilyInterfaceNode struct{
    proxy *in.MPredicateProxy
    itf *in.InterfaceT
    impls scalasorted.Set[in.Type]
}
func scopedFamilyTypeSetHash(types scalasorted.Set[in.Type])(uint32,bool){
    hashes:=make([]uint32,0,types.Len())
    if !types.Each(func(t in.Type)bool{
        h,known:=in.ScopedSourceInternalTypeHash(t)
        if !known{return false}
        hashes=append(hashes,h)
        return true
    }){return 0,false}
    return gutil.ScalaSetValueHash(hashes),true
}
func scopedFamilyImplementationHash(p *scopedFamilyImplementationPair)(uint32,bool){
    if p==nil{return 0,false}
    itf,ok:=in.ScopedSourceInternalTypeHash(p.itf);if !ok{return 0,false}
    impls,ok:=scopedFamilyTypeSetHash(p.impls);if !ok{return 0,false}
    return gutil.ScalaCaseClassValueHash("Tuple2",itf,impls)
}
func scopedFamilyImplementationEqual(a,b *scopedFamilyImplementationPair)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,known:=in.ScopedSourceInternalTypeEqual(a.itf,b.itf)
    if !known||!same{return same,known}
    // Source Map keys are unique, so distinct entries cannot reach
    // the set operand with equal interface keys. Retain the established
    // TreeSet equality domain if demanded; unknown same-Ordering
    // distinct wrappers are not silently compared by slice equality.
    return scalasorted.EqualIndependentOrdering(a.impls,b.impls)
}
func scopedFamilyNodeHash(p *scopedFamilyInterfaceNode)(uint32,bool){
    if p==nil{return 0,false}
    proxy,ok:=in.ScopedSourceInternalProxyHash(p.proxy);if !ok{return 0,false}
    itf,ok:=in.ScopedSourceInternalTypeHash(p.itf);if !ok{return 0,false}
    impls,ok:=scopedFamilyTypeSetHash(p.impls);if !ok{return 0,false}
    return gutil.ScalaCaseClassValueHash("Tuple3",proxy,itf,impls)
}
func scopedFamilyNodeEqual(a,b *scopedFamilyInterfaceNode)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,known:=in.ScopedSourceInternalProxyEqual(a.proxy,b.proxy)
    if !known||!same{return same,known}
    same,known=in.ScopedSourceInternalTypeEqual(a.itf,b.itf)
    if !known||!same{return same,known}
    return scalasorted.EqualIndependentOrdering(a.impls,b.impls)
}

// The retained result's Ops is shared by the subsequent actual node
// maps/concat. One fresh tuple3 Ordering.by(_._1) is allocated at the
// original start, before accessing the source implementation map.
func scopedFamilyImplementedNodes(table *in.LookupTable)(scalachamp.Set[*scopedFamilyInterfaceNode],*scalachamp.Ops[*scopedFamilyInterfaceNode],bool){
    var zero scalachamp.Set[*scopedFamilyInterfaceNode]
    order,known:=scalasorted.NewOps(
        func(a,b *scopedFamilyInterfaceNode)(bool,bool){return a==b,true},
        func(a,b *scopedFamilyInterfaceNode)(int,bool){
            if a==nil||b==nil{return 0,false}
            return in.ScopedSourceInternalProxyCompare(a.proxy,b.proxy)
        })
    if !known{return zero,nil,false}
    nodeOps,known:=scalachamp.NewOps(scopedFamilyNodeHash,scopedFamilyNodeEqual,
        func(a,b *scopedFamilyInterfaceNode)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
    if !known{return zero,nil,false}
    implementations,selected:=table.ScopedSourceImplementations()
    if !selected{return zero,nil,false}
    pairOps,known:=scalachamp.NewOps(scopedFamilyImplementationHash,scopedFamilyImplementationEqual,
        func(a,b *scopedFamilyImplementationPair)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
    if !known{return zero,nil,false}
    // getImplementations.toSet: fresh actual Map iterator entry Tuple2,
    // original generic SetBuilder; do not sort or project display keys.
    pairs,known:=scalachamp.NewBuilder(pairOps,scalachamp.SetFactory)
    if !known||!implementations.Each(func(e scalachamp.MapEntry[*in.InterfaceT,scalasorted.Set[in.Type]])bool{
        return pairs.Add(&scopedFamilyImplementationPair{e.Key,e.Value})
    }){return zero,nil,false}
    nodes,known:=scalachamp.FlatMap(pairs.Result(),nodeOps,func(p *scopedFamilyImplementationPair)(scalachamp.Batch[*scopedFamilyInterfaceNode],bool){
        var failed scalachamp.Batch[*scopedFamilyInterfaceNode]
        members,selected:=table.ScopedSourceLookupMembers(p.itf)
        if !selected{return failed,false}
        // SortedSet.collect MPredicateProxy using this invocation's
        // actual fresh implicit ordering before the separate map.
        predOrder,ok:=scalasorted.NewOps(
            func(a,b *in.MPredicateProxy)(bool,bool){return in.ScopedSourceInternalProxySame(a,b)},
            func(a,b *in.MPredicateProxy)(int,bool){return in.ScopedSourceInternalProxyCompare(a,b)})
        if !ok{return failed,false}
        preds,ok:=scalasorted.NewBuilder(predOrder)
        if !ok||!members.Each(func(m in.MemberProxy)bool{
            if proxy,selected:=m.(*in.MPredicateProxy);selected{return preds.Add(proxy)}
            return true
        }){return failed,false}
        chosen,ok:=preds.Result()
        if !ok{return failed,false}
        mapped,ok:=scalasorted.NewBuilder(order)
        if !ok||!chosen.Each(func(proxy *in.MPredicateProxy)bool{
            return mapped.Add(&scopedFamilyInterfaceNode{proxy,p.itf,p.impls})
        }){return failed,false}
        inner,ok:=mapped.Result()
        if !ok{return failed,false}
        values,ok:=inner.Elements()
        if !ok{return failed,false}
        // Source outer SetBuilder.addAll on a SortedSet follows ordinary
        // per-item iteration, not immutable HashSet stored-hash transfer.
        return scalachamp.Values(values),true
    })
    if !known{return zero,nil,false}
    return nodes,nodeOps,true
}
