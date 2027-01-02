// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned StatsCollector.scala65,88–93,230; Scala 2.13.18
// collection/Map.scala63–74 and MurmurHash3.scala55–63,410–429.
// Exact first-list GobraMemberEntry(info,viperMembers) structural law
// on the same actual collector's retained products under its lock.
// Nested mutable-map contents are NOT replaced by member name/info.
package reporting

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

func sourceStatsViperMembersSize(m *sourceStatsTrieMap[*sourceStatsViperMemberEntry])(int,bool){
    snapshot,known:=m.snapshot()
    if !known{return 0,false}
    n:=0
    ok:=snapshot.each(func(_ string,_ *sourceStatsViperMemberEntry)bool{n++;return true})
    return n,ok
}

// Original collection.Map.equals: same reference first, then size
// equality, THEN left traversal of bindings and exact right.get(k)
// value == left value. Actual source nested mutable maps are retained.
func sourceStatsViperMembersEqual(a,b *sourceStatsTrieMap[*sourceStatsViperMemberEntry])(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    x,xKnown:=sourceStatsViperMembersSize(a)
    y,yKnown:=sourceStatsViperMembersSize(b)
    if !xKnown||!yKnown{return false,false}
    if x!=y{return false,true}
    snapshot,known:=a.snapshot()
    if !known{return false,false}
    equal:=true
    snapshot.each(func(key string,left *sourceStatsViperMemberEntry)bool{
        right,found,ok:=b.get(key)
        if !ok{known=false;return false}
        if !found{equal=false;return false}
        equal,known=sourceStatsViperMemberEqual(right,left)
        return equal&&known
    })
    return equal,known
}

// MurmurHash3.mapHash iterates actual bindings, hashing key/value
// Tuple2 with original prefix and unordered accumulation. Even the
// same nested map object has content hash, not reference hash.
func sourceStatsViperMembersHash(m *sourceStatsTrieMap[*sourceStatsViperMemberEntry])(uint32,bool){
    snapshot,known:=m.snapshot()
    if !known{return 0,false}
    var hashes []uint32
    if !snapshot.each(func(key string,v *sourceStatsViperMemberEntry)bool{
        k,known:=util.ScalaUTF16StringHash(key);if !known{return false}
        h,known:=sourceStatsViperMemberHash(v);if !known{return false}
        pair,known:=util.ScalaCaseClassValueHash("Tuple2",k,h);if !known{return false}
        hashes=append(hashes,pair);return true
    }){return 0,false}
    return util.ScalaMapValueHash(hashes),true
}

func sourceStatsGobraEntryEqual(a,b *sourceStatsGobraMemberEntry)(bool,bool){
    if a==nil||b==nil||a.owner==nil||a.owner!=b.owner{return false,false}
    if a==b{return true,true}
    equal,known:=sourceGobraMemberInfoEqual(a.info,b.info)
    if !equal||!known{return equal,known}
    return sourceStatsViperMembersEqual(a.viperMembers,b.viperMembers)
}
func sourceStatsGobraEntryHash(a *sourceStatsGobraMemberEntry)(uint32,bool){
    if a==nil||a.owner==nil{return 0,false}
    info,known:=sourceGobraMemberInfoHash(a.info)
    if !known{return 0,false}
    entries,known:=sourceStatsViperMembersHash(a.viperMembers)
    if !known{return 0,false}
    return util.ScalaCaseClassValueHash("GobraMemberEntry",info,entries)
}

// One exact same-collector Set domain, constructed while the collector
// lock prevents mutation of participating member products. The future
// dependency query uses this only transiently, never caches a hash of
// mutable nested members past that lock or admits foreign owners.
func (m *sourceStatsMemberIndexes) dependencyEntryOps()(*scalachamp.Ops[*sourceStatsGobraMemberEntry],bool){
    if m==nil{return nil,false}
    owns:=func(a *sourceStatsGobraMemberEntry)bool{return a!=nil&&a.owner==m}
    return scalachamp.NewOps(
        func(a *sourceStatsGobraMemberEntry)(uint32,bool){
            if !owns(a){return 0,false}
            return sourceStatsGobraEntryHash(a)
        },
        func(a,b *sourceStatsGobraMemberEntry)(bool,bool){
            if !owns(a)||!owns(b){return false,false}
            return sourceStatsGobraEntryEqual(a,b)
        },
        func(a,b *sourceStatsGobraMemberEntry)(bool,bool){
            if !owns(a)||!owns(b){return false,false}
            return a==b,true
        })
}
