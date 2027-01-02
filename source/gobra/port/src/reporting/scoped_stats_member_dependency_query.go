// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned StatsCollector.scala88–93: actual source dependencies().
// Caller holds real collector read/write lock for the entire producer
// and consumption; never retain a mutable-entry hash beyond that lock.
package reporting

import "gobra-direct/viper/deps/scalachamp"

// First obtain the nested TrieMap.values readonly snapshot. Each
// Viper entry's dependencies is an immutable source Set[String]:
// its own flatMap uses the actual Set/HashSet factory (not a plain
// append, Go map, or one combined builder). Flatten those inner Set
// iterators in source order into the outer Iterable, then filter
// self-id after all reverse lookups complete, then actual .toSet.
// This preserves both source duplicate replacement and hash iteration
// order without treating id or GobraMemberInfo as the product key.
func (e *sourceStatsGobraMemberEntry) dependencies()(scalachamp.Set[*sourceStatsGobraMemberEntry],bool){
    var zero scalachamp.Set[*sourceStatsGobraMemberEntry]
    if e==nil||e.owner==nil||e.viperMembers==nil{return zero,false}
    owner:=e.owner
    ops,known:=owner.dependencyEntryOps()
    if !known{return zero,false}
    values,known:=e.viperMembers.snapshot()
    if !known{return zero,false}
    var flattened []*sourceStatsGobraMemberEntry
    if !values.each(func(_ string,viper *sourceStatsViperMemberEntry)bool{
        if viper==nil||!viper.dependencies.valid()||viper.dependencies.domain!=owner.dependencies{return false}
        inner,known:=scalachamp.FlatMap(viper.dependencies.values,ops,
            func(dep string)(scalachamp.Batch[*sourceStatsGobraMemberEntry],bool){
                // Source viperMemberKey(taskName,dep) then actual
                // reverse map.get yields None or Some of its old entry.
                candidate,found,known:=owner.viperMemberNameGobraMemberMap.get(viperMemberKey(viper.taskName,dep))
                if !known{return scalachamp.Batch[*sourceStatsGobraMemberEntry]{},false}
                if !found{return scalachamp.Values([]*sourceStatsGobraMemberEntry(nil)),true}
                if candidate==nil||candidate.owner!=owner{return scalachamp.Batch[*sourceStatsGobraMemberEntry]{},false}
                return scalachamp.Values([]*sourceStatsGobraMemberEntry{candidate}),true
            })
        if !known{return false}
        return inner.Each(func(candidate *sourceStatsGobraMemberEntry)bool{
            flattened=append(flattened,candidate)
            return true
        })
    }){return zero,false}
    // Original outer filter evaluates after the outer flatMap, and
    // .toSet uses Set factory independently of any inner HashSet.
    filtered:=make([]*sourceStatsGobraMemberEntry,0,len(flattened))
    for _,candidate:=range flattened{
        if candidate.info.ID()!=e.info.ID(){filtered=append(filtered,candidate)}
    }
    b,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory)
    if !known||!b.AddValues(filtered){return zero,false}
    return b.Result(),true
}
