// Pinned Gobra Program.scala:91–129 actual lazy transitive pair body.
// Source direct immutable maps, actual Scala Map.map and SortedSet.flatMap
// source factories. No ordinary string-key projection or activation.
package internal

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
)

type scopedLookupTransitivePair struct{
    implementations SourceInterfaceImplementationsMap
    memberProxies SourceMemberProxiesMap
}

func newScopedSourceTypeOrdering()(*scalasorted.Ops[Type],bool){
    // Fresh source implicit Ordering.ordered[Type] object per invocation.
    return scalasorted.NewOps(ScopedSourceInternalTypeSame,SourceInternalTypeCompare)
}
func scopedEmptySourceTypeSortedSet()(scalasorted.Set[Type],bool){
    ops,ok:=newScopedSourceTypeOrdering()
    if !ok{return scalasorted.Set[Type]{},false}
    return scalasorted.FromSeq([]Type(nil),ops)
}
// Compute the original source lazy pair without publishing a partial
// result. Its owner must retain the successful pair once, separately
// from construction. Both res vars are immutable Map snapshots.
func computeScopedLookupTransitive(fields ScopedSourceLookupTableFields)(scopedLookupTransitivePair,bool){
    var zero scopedLookupTransitivePair
    if !fields.valid(){return zero,false}
    res:=fields.InterfaceImplementations
    resMemberProxies:=fields.MemberProxies

    // The outer source for expression captures the initial res value.
    // Its guard/updates inside the traversal use the CURRENT res var.
    initial:=res
    if !initial.Each(func(entry scalachamp.MapEntry[*InterfaceT,scalasorted.Set[Type]])bool{
        return entry.Value.Each(func(t Type)bool{
            itf,yes:=t.(*InterfaceT)
            if !yes{return true}
            present,known:=res.Contains(itf)
            if !known{return false}
            if present{return true}
            empty,ok:=scopedEmptySourceTypeSortedSet()
            if !ok{return false}
            updated,ok:=res.Updated(itf,empty)
            if !ok{return false}
            res=updated
            return true
        })
    }){return zero,false}

    change:=false
    temp:=res
    // Source val mapsTo = temp.compose[Type]{ case t:InterfaceT => t }:
    // the immutable Map operand is captured ONCE, not reassigned temp.
    mapsTo:=temp
    trans:=func(key *InterfaceT,t Type)(scalasorted.Set[Type],bool){
        var unavailable scalasorted.Set[Type]
        if itf,yes:=t.(*InterfaceT);yes{
            set,found,known:=mapsTo.Get(itf)
            if !known{return unavailable,false}
            if found{
                change=true
                // res += (key -> (res(key) ++ set)), before proxy reads.
                old,present,known:=res.Get(key)
                if !known||!present{return unavailable,false}
                joined,ok:=scalasorted.Concat(old,set)
                if !ok{return unavailable,false}
                updated,ok:=res.Updated(key,joined)
                if !ok{return unavailable,false}
                res=updated

                // Original two get operands are evaluated left-to-right
                // on the CURRENT resMemberProxies, not on a prior round.
                left,leftFound,known:=resMemberProxies.Get(t)
                if !known{return unavailable,false}
                right,rightFound,known:=resMemberProxies.Get(key)
                if !known{return unavailable,false}
                merged,ok:=scopedLookupMergeProxies(left,leftFound,right,rightFound)
                if !ok{return unavailable,false}
                proxies,ok:=resMemberProxies.Updated(t,merged)
                if !ok{return unavailable,false}
                resMemberProxies=proxies
                return set,true
            }
        }
        // Source unmatched partial-function branch creates a fresh
        // empty SortedSet, not a retained shared empty or Go nil.
        return scopedEmptySourceTypeSortedSet()
    }

    for{
        // Original do { change=false; temp=temp.map(...) } while(change).
        change=false
        ops:=SourceInterfaceImplementationsMapOps()
        builder,ok:=scalachamp.NewMapBuilder(ops,temp.Factory())
        if !ok{return zero,false}
        // Actual Map.map traverses its input snapshot and adds each pair
        // to its actual factory builder after full SortedSet.flatMap.
        // res/resMemberProxies mutations happen inside trans in order,
        // and every callback is added to the mutable TreeSet builder
        // before the next source element. No guessed closure or sorting.
        if !temp.Each(func(entry scalachamp.MapEntry[*InterfaceT,scalasorted.Set[Type]])bool{
            ordering,ok:=newScopedSourceTypeOrdering()
            if !ok{return false}
            reached,ok:=scalasorted.FlatMap(entry.Value,ordering,func(t Type)(scalasorted.Set[Type],bool){
                return trans(entry.Key,t)
            })
            if !ok{return false}
            return builder.Add(entry.Key,reached)
        }){return zero,false}
        temp=builder.Result()
        if !change{break}
    }
    return scopedLookupTransitivePair{res,resMemberProxies},true
}
