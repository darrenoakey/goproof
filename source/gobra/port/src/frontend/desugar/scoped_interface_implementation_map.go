// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Desugar.scala:3555–3561 and Scala 2.13.18 immutable Set/HashSet,
// StrictOptimizedIterableOps.map and StrictOptimizedMapOps.map.
// Copyright (c) 2011-2020 ETH Zurich; MPL 2.0.
// Dormant actual body of the local lazy interfaceImplementations value.
// Its selection, cache publication and combined LookupTable are separate.
package desugar

import (
    in "gobra-direct/ast/ast_internal"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/reporting"
    "gobra-direct/theory"
    "gobra-direct/viper/rt"
)

type scopedLoweredInterfaceMap = in.SourceInterfaceImplementationsMap

// Execute the actual source lazy-val body with the original attribution
// operation and the named pinned source Type.compare operation, never
// an arbitrary callback or pretty-string ordering.
func (d *desugarer) buildScopedInterfaceImplementations() (scopedLoweredInterfaceMap,bool){
    var zero scopedLoweredInterfaceMap
    if d==nil||d.scopedAttribution==nil{return zero,false}
    a:=d.scopedAttribution
    original,ok:=a.owner(d.info).ScopedInterfaceImplementationsIn(a.scope)
    if !ok{return zero,false}

    // Map.map produces a new map with the actual source's mapFactory.
    // A builder duplicate update does not compare value references.
    mapOps:=in.SourceInterfaceImplementationsMapOps()
    output,ok:=scalachamp.NewMapBuilder(mapOps,original.Factory())
    if !ok{return zero,false}
    types,ok:=scalachamp.NewOps(in.ScopedSourceInternalTypeHash,in.ScopedSourceInternalTypeEqual,in.ScopedSourceInternalTypeSame)
    if !ok{return zero,false}
    if !original.Each(func(entry scalachamp.MapEntry[*st.InterfaceT,scalachamp.Set[st.Type]])bool{
        // Tuple's first component is evaluated before implTs.map.
        itf,found:=d.interfaceType(d.typeD(entry.Key,theory.Exclusive,reporting.ParserUnsourcedSingleton))
        if !found{panic(rt.NewNoSuchElementException("None.get"))}
        // StrictOptimizedIterableOps.map chooses the actual receiver
        // factory before iterating. Evaluate each typeD and add it once,
        // retaining structural set deduplication prior to SortedSet order.
        mapped,ok:=scalachamp.NewBuilder(types,entry.Value.Factory())
        if !ok{return false}
        if !entry.Value.Each(func(t st.Type)bool{
            lowered:=d.typeD(t,theory.Exclusive,reporting.ParserUnsourcedSingleton)
            return mapped.Add(lowered)
        }){return false}
        // toSeq follows the resulting Set's order, not the original Set's
        // order and not the order of a native map or sorted Go slice.
        sequence,ok:=mapped.Result().Elements()
        if !ok{return false}
        impls,ok:=scopedInterfaceImplementationSortedTypes(sequence)
        if !ok{return false}
        return output.Add(itf,impls)
    }){return zero,false}
    return output.Result(),true
}

// Actual source lazy val is retained on this synchronous package Desugarer,
// not on TypeInfo or a shared generation. The source entrypoint visits each
// package, then combines the same desugarer objects sequentially. A failed
// body computation never publishes the cache; a later source call reuses
// the successful value without replaying typeD registration effects.
// The named source comparator is fixed, including on cache hits.
func (d *desugarer) scopedInterfaceImplementations() (scopedLoweredInterfaceMap,bool) {
    var zero scopedLoweredInterfaceMap
    if d==nil||d.scopedAttribution==nil{return zero,false}
    if d.scopedInterfaceImplementationsCache!=nil{return *d.scopedInterfaceImplementationsCache,true}
    result,ok:=d.buildScopedInterfaceImplementations()
    if !ok{return zero,false}
    d.scopedInterfaceImplementationsCache=&result
    return result,true
}

// Desugar.scala:125–128 combineLookupTable's actual combinedImplementations
// value. First finish the whole Vector flatMap of local lazy maps' toSeq,
// then groupMapReduce(_._1)(_._2)(_ ++ _). A reduction uses the retained
// source TreeSet ordering objects and actual concat dispatch, not a
// recomputed sorting, set of serialized strings, or native map range.
func combineScopedInterfaceImplementations(desugarers []*desugarer) (scopedLoweredInterfaceMap,bool){
    var zero scopedLoweredInterfaceMap
    var entries []scalachamp.MapEntry[*in.InterfaceT,scalasorted.Set[in.Type]]
    // All package desugarers in the actual root share its unique source
    // attribution operation object; check each before forcing its lazy val.
    var attribution *scopedLoweringAttribution
    for i,d:=range desugarers{
        if d==nil||d.scopedAttribution==nil{return zero,false}
        if i==0{attribution=d.scopedAttribution}else if attribution!=d.scopedAttribution{return zero,false}
        local,ok:=d.scopedInterfaceImplementations()
        if !ok{return zero,false}
        if !local.Each(func(entry scalachamp.MapEntry[*in.InterfaceT,scalasorted.Set[in.Type]])bool{
            entries=append(entries,entry);return true
        }){return zero,false}
    }
    ops:=in.SourceInterfaceImplementationsMapOps()
    return scalachamp.GroupMapReduceVector(entries,ops,
        func(e scalachamp.MapEntry[*in.InterfaceT,scalasorted.Set[in.Type]])(*in.InterfaceT,bool){return e.Key,true},
        func(e scalachamp.MapEntry[*in.InterfaceT,scalasorted.Set[in.Type]])(scalasorted.Set[in.Type],bool){return e.Value,true},
        scalasorted.Concat[in.Type])
}
