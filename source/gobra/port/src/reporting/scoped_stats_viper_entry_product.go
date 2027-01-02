// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned Gobra StatsCollector.scala102–113,158–173,204–227.
// Actual source-only ViperMemberEntry product with the retained immutable
// dependency Set. No shadow field on the ordinary record or active event
// route. The future selected collector must use only this source record.
package reporting

import (
    "unicode/utf8"
    "gobra-direct/util"
    vpr "gobra-direct/viper/silver"
)

type sourceStatsViperMemberEntry struct{
    memberName,taskName string
    time int64
    nodeType ViperNodeType
    dependencies sourceStatsDependencySet
    success,cached,fromImport,hasBody,verified bool
    id string // actual derived val in first constructor body, not product
}
func newSourceStatsViperMemberEntry(memberName,taskName string,time int64,nodeType ViperNodeType,
    dependencies sourceStatsDependencySet,success,cached,fromImport,hasBody,verified bool,
)*sourceStatsViperMemberEntry{
    return &sourceStatsViperMemberEntry{memberName,taskName,time,nodeType,dependencies,success,cached,fromImport,hasBody,verified,
        viperMemberKey(taskName,memberName)}
}

// Actual addViperMember's source product argument order after the real
// same-request memberInfo lookup and !isBuiltIn guard. No extra native
// dependency traversal; selected caller must invoke only this producer.
func (d *sourceStatsDependencyDomain) memberEntry(member vpr.Member,taskName string,memberInfo GobraMemberInfo,
    time int64,cached,verified,success bool,
)(*sourceStatsViperMemberEntry,bool){
    name:=member.Name()
    tag:=statsViperMemberKind(member)
    dependencies,known:=d.memberDependencies(member)
    if !known{return nil,false}
    hasBody:=statsViperMemberHasBody(member)
    return newSourceStatsViperMemberEntry(name,taskName,time,tag,dependencies,success,cached,memberInfo.IsImported,hasBody,verified),true
}

// Pinned Scala Statics.java55–60: longHash preserves the int value
// for all signed 32-bit values, else java.lang.Long.hashCode.
func sourceStatsLongHash(n int64)uint32{
    if int64(int32(n))==n{return uint32(n)}
    return uint32(uint64(n)^uint64(n)>>32)
}

// Source generated equals primitive fields (Long and five Booleans)
// first, then original remaining field order. Exact self reference
// retained on this source product; no guessed String identity.
func sourceStatsViperMemberEqual(a,b *sourceStatsViperMemberEntry)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    if a.time!=b.time||a.success!=b.success||a.cached!=b.cached||a.fromImport!=b.fromImport||
        a.hasBody!=b.hasBody||a.verified!=b.verified{return false,true}
    for _,pair:=range [2][2]string{{a.memberName,b.memberName},{a.taskName,b.taskName}}{
        if !utf8.ValidString(pair[0])||!utf8.ValidString(pair[1]){return false,false}
        if pair[0]!=pair[1]{return false,true}
    }
    x,xKnown:=sourceViperNodeTypeID(a.nodeType)
    y,yKnown:=sourceViperNodeTypeID(b.nodeType)
    if !xKnown||!yKnown{return false,false}
    if x!=y{return false,true}
    return a.dependencies.equal(b.dependencies)
}
func sourceStatsViperMemberHash(a *sourceStatsViperMemberEntry)(uint32,bool){
    if a==nil{return 0,false}
    name,known:=util.ScalaUTF16StringHash(a.memberName)
    if !known{return 0,false}
    task,known:=util.ScalaUTF16StringHash(a.taskName)
    if !known{return 0,false}
    tag,known:=sourceViperNodeTypeID(a.nodeType)
    if !known{return 0,false}
    dependencies,known:=a.dependencies.hash()
    if !known{return 0,false}
    return util.ScalaCaseClassValueHash("ViperMemberEntry",name,task,sourceStatsLongHash(a.time),tag,dependencies,
        sourceStatsBooleanHash(a.success),sourceStatsBooleanHash(a.cached),sourceStatsBooleanHash(a.fromImport),
        sourceStatsBooleanHash(a.hasBody),sourceStatsBooleanHash(a.verified))
}

// Actual StatsCollector.scala210–223 constructor for repeated Viper
// result in a task, called only after the owning TrieMap lookup. Source
// Long wraps, dependencies ++ occurs before Boolean fields and retains
// actual immutable Set output. No merge by name across distinct keys.
func sourceStatsMergeViperMember(old,next *sourceStatsViperMemberEntry)(*sourceStatsViperMemberEntry,bool){
    if old==nil||next==nil{return nil,false}
    time:=old.time+next.time
    dependencies,known:=old.dependencies.concat(next.dependencies)
    if !known{return nil,false}
    return newSourceStatsViperMemberEntry(old.memberName,old.taskName,time,old.nodeType,dependencies,
        old.success&&next.success,old.cached||next.cached,old.fromImport,old.hasBody||next.hasBody,
        old.verified||(!next.fromImport&&next.verified&&next.hasBody)),true
}
