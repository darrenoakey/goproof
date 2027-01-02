// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala 133-147. Scala 2.13.18
// List.partition, List.map, List.toList and SeqOps.sorted.
// The latter uses the separately reviewed default JDK21 TimSort.
// Selected retained List continuation, not active generator dispatch.
package silver

import "gobra-direct/viper/deps/timsort"

// Actual grouped Tuple2, created once after sameVars.map(_._1)
// and sameVars.head._2.toList. List.toList retains the extra List.
type scopedSourceTriggerGroup struct{
    triggers *scopedSourceTriggerList[*TriggerSet[Exp]]
    extra *scopedSourceTriggerList[*LocalVar]
    // Retain the actual source map inputs, not a reconstructed terms List.
    candidates *scopedSourceTriggerList[*scopedSourceTriggerCandidate]
}

// Actual List.partition: both builders collect values in iterator order.
// List's override reuses the original List when either side is Nil;
// otherwise both results are the newly built List occurrences.
func sourceTriggerPartitionCandidates(input *scopedSourceTriggerList[*scopedSourceTriggerCandidate])(
    *scopedSourceTriggerList[*scopedSourceTriggerCandidate],*scopedSourceTriggerList[*scopedSourceTriggerCandidate],bool){
    if input==nil{return nil,nil,true}
    var same,rest []*scopedSourceTriggerCandidate
    for n:=input;n!=nil;n=n.tail{
        if !input.head.bound()||!n.head.bound(){return nil,nil,false}
        equal,known:=sourceTriggerListEqual(input.head.extra,n.head.extra,SourceLocalVarEqual)
        if !known{return nil,nil,false}
        if equal{same=append(same,n.head)}else{rest=append(rest,n.head)}
    }
    if len(same)==0{return nil,input,true}
    if len(rest)==0{return input,nil,true}
    return sourceTriggerListFromBuilderValues(same),sourceTriggerListFromBuilderValues(rest),true
}

// Scala List.length/size is an Int traversal, not an inferred set
// cardinality, nor a precomputed sort key. Called by each comparison
// in source Ordering.on rather than memoizing the projection.
func sourceTriggerExtraSize(xs *scopedSourceTriggerList[*LocalVar])int32{
    var n int32
    for ;xs!=nil;xs=xs.tail{n++}
    return n
}
func sourceTriggerGroupOrder(left,right *scopedSourceTriggerGroup)int{
    l:=sourceTriggerExtraSize(left.extra)
    r:=sourceTriggerExtraSize(right.extra)
    if l<r{return -1}
    if l>r{return 1}
    return 0
}

// Actual SeqOps.sorted: List length, new builder, zero/one no
// comparator call, otherwise copied array, original default stable
// comparator TimSort, and a newly built result List in array order.
func sourceTriggerSortGroups(groups *scopedSourceTriggerList[*scopedSourceTriggerGroup])(*scopedSourceTriggerList[*scopedSourceTriggerGroup],bool){
    values:=sourceTriggerListValues(groups)
    if !timsort.SourceLength(len(values)){return nil,false}
    if len(values)>1{timsort.Sort(values,sourceTriggerGroupOrder)}
    return sourceTriggerListFromBuilderValues(values),true
}

func scopedSourceGroupTriggerCandidates(candidates *scopedSourceTriggerList[*scopedSourceTriggerCandidate])(*scopedSourceTriggerList[*scopedSourceTriggerGroup],bool){
    var grouped *scopedSourceTriggerList[*scopedSourceTriggerGroup]
    for candidates!=nil{
        same,rest,known:=sourceTriggerPartitionCandidates(candidates)
        if !known||same==nil{return nil,false}
        // Original assignment precedes the strict List.map.
        candidates=rest
        var triggers []*TriggerSet[Exp]
        for n:=same;n!=nil;n=n.tail{
            if !n.head.bound(){return nil,false}
            triggers=append(triggers,n.head.trigger)
        }
        mapped:=sourceTriggerListFromBuilderValues(triggers)
        group:=&scopedSourceTriggerGroup{mapped,same.head.extra,same}
        // Original +:= prepends, including equal-key group order
        // before final stable sort; not native append.
        grouped=sourceTriggerListCons(group,grouped)
    }
    return sourceTriggerSortGroups(grouped)
}
