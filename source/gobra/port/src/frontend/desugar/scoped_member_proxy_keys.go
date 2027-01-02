// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06
// Desugar.scala:145–148 and Scala 2.13.18 StrictOptimizedMapOps,
// StrictOptimizedIterableOps.flatMap, SetOps.union and immutable.Set.from.
// Dormant actual computeMemberProxies source first phase.
package desugar

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
)

// itfImpls.flatMap { case (k,v) => v union Set(k) }.toSet.
// The map's non-pair flatMap selects the ordinary strict Iterable
// factory, not Map and not Set. Complete all source TreeSet union and
// ordered iteration effects before the final toSet builder starts.
func scopedComputeMemberProxyKeys(itfImpls scopedLoweredInterfaceMap)(scalachamp.Set[in.Type],bool){
    var zero scalachamp.Set[in.Type]
    if !itfImpls.Valid(){return zero,false}
    var flattened []in.Type
    if !itfImpls.Each(func(entry scalachamp.MapEntry[*in.InterfaceT,scalasorted.Set[in.Type]])bool{
        // Actual Set(k) is Set1. TreeSet.union delegates to concat and
        // selects the generic iterator branch with one key.
        together,ok:=scalasorted.ConcatSingleton[in.Type](entry.Value,entry.Key)
        if !ok{return false}
        return together.Each(func(t in.Type)bool{
            flattened=append(flattened,t);return true
        })
    }){return zero,false}
    ops,ok:=scalachamp.NewOps(in.ScopedSourceInternalTypeHash,in.ScopedSourceInternalTypeEqual,in.ScopedSourceInternalTypeSame)
    if !ok{return zero,false}
    // Iterable.toSet delegates to immutable.Set.from on that non-Set
    // receiver. In particular it does not retain a TreeSet or HashSet
    // factory from any individual union result.
    builder,ok:=scalachamp.NewBuilder(ops,scalachamp.SetFactory)
    if !ok{return zero,false}
    for _,t:=range flattened{if !builder.Add(t){return zero,false}}
    return builder.Result(),true
}
