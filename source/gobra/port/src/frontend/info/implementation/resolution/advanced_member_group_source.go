// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AdvancedMemberSet.scala, baa53cceb32035d0edf36bad9f132a92a16d8d06,
// init lines 88-115. Dormant source stages; no existing map owner calls these.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

type advancedMemberGroups[M st.TypeMember] struct {
    domain *PreparedMemberNameDomain[M]
    groups scalachamp.Map[MemberNameReference,[]MemberNameReference]
    member scalachamp.Map[MemberNameReference,M]
    dups scalachamp.Set[MemberNameReference]
}

// advancedMemberInitGroups translates the source through groups, member,
// dups, preserving phase boundaries. The input is the original source
// nmp Vector (extractMemberName(tm) -> tm), supplied by the exact owner.
// No keySet.map/toMap step is approximated here because the resulting
// tuple hash/identity depends on the full source member carrier contract.
func advancedMemberInitGroups[M st.TypeMember](nmp []scalachamp.MapEntry[MemberNameReference,M],domain *PreparedMemberNameDomain[M],sameVector func([]MemberNameReference,[]MemberNameReference)(bool,bool),sameMember func(M,M)(bool,bool)) (advancedMemberGroups[M],bool) {
    var zero advancedMemberGroups[M]
    if !domain.valid(){return zero,false}
    names:=domain.names
    groupOps,ok:=scalachamp.NewMapOps(names,sameVector);if !ok{return zero,false}
    memberOps,ok:=scalachamp.NewMapOps(names,sameMember);if !ok{return zero,false}
    // nmp.map(_._1) is fully evaluated before groupBy(identity).
    keys:=make([]MemberNameReference,0,len(nmp))
    for _,entry:=range nmp{keys=append(keys,entry.Key)}
    groups,ok:=scalachamp.GroupByVector(keys,groupOps,func(n MemberNameReference)(MemberNameReference,bool){return n,true})
    if !ok{return zero,false}
    // nmp.toMap: generic immutable Map builder; duplicates overwrite
    // values in source order, with the original factory/promotion semantics.
    mb,ok:=scalachamp.NewMapBuilder(memberOps,scalachamp.SmallMapFactory)
    if !ok||!mb.AddEntries(nmp){return zero,false}
    member:=mb.Result()
    // groups.collect returns an Iterable of duplicate names. Complete that
    // strict traversal before toSet invokes the generic Set builder.
    var duplicateNames []MemberNameReference
    if !groups.Each(func(entry scalachamp.MapEntry[MemberNameReference,[]MemberNameReference])bool{
        if len(entry.Value)>1{duplicateNames=append(duplicateNames,entry.Key)}
        return true
    }){return zero,false}
    db,ok:=scalachamp.NewBuilder(names,scalachamp.SetFactory)
    if !ok||!db.AddValues(duplicateNames){return zero,false}
    return advancedMemberGroups[M]{domain:domain,groups:groups,member:member,dups:db.Result()},true
}
