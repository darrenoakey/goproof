// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AdvancedMemberSet.scala baa53cceb32035d0edf36bad9f132a92a16d8d06,
// init composition over exact independent collection and product callbacks.
// Dormant result is intentionally NOT the current AdvancedMemberSet, whose
// live internal native maps do not preserve this source collection history.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

// PreparedMemberNameDomain owns one actual key/record Ops pair for all
// prepared source AdvancedMemberSets of the selected generation. Fresh sets
// retain their actual allocated tuple objects; matching text never creates
// a new name witness or a new Ops instance.
type PreparedMemberNameDomain[M st.TypeMember] struct {
    names *scalachamp.Ops[MemberNameReference]
    records *scalachamp.MapOps[MemberNameReference,*Record[M]]
}
func NewPreparedMemberNameDomain[M st.TypeMember]() (*PreparedMemberNameDomain[M],bool) {
    names,ok:=NewMemberNameReferenceOps();if !ok{return nil,false}
    records,ok:=preparedMemberRecordOps[M](names);if !ok{return nil,false}
    return &PreparedMemberNameDomain[M]{names:names,records:records},true
}
func (d *PreparedMemberNameDomain[M]) valid() bool {
    return d!=nil&&d.names!=nil&&d.records!=nil
}

// PreparedAdvancedMemberSet is the complete init's ordered map/set carrier,
// still separate from the live member-set API. Its references are the newly
// constructed source AdvancedMemberSet objects in the prepared phase.
type PreparedAdvancedMemberSet[M st.TypeMember] struct {
    internal scalachamp.Map[MemberNameReference,*Record[M]]
    duplicates scalachamp.Set[MemberNameReference]
    domain *PreparedMemberNameDomain[M]
}

func (s *PreparedAdvancedMemberSet[M]) UsesMemberNameDomain(d *PreparedMemberNameDomain[M]) bool {
    return s!=nil&&d.valid()&&s.domain==d&&s.internal.Valid()&&s.duplicates.Valid()
}

// PrepareAdvancedMemberSet composes the real source init in order, first
// collecting all (member name, member) pairs, then groupBy/toMap/duplicates,
// then distinct.map(tuple).toMap. All input-specific callbacks carry their
// own explicit source-law availability; no unsupported result is published.
func PrepareAdvancedMemberSet[M st.TypeMember](domain *PreparedMemberNameDomain[M],members []M,admitMember func(M)bool,vectorSame func([]MemberNameReference,[]MemberNameReference)(bool,bool),memberSame func(M,M)(bool,bool),memberHash func(M)(uint32,bool),memberEqual func(M,M)(bool,bool)) (*PreparedAdvancedMemberSet[M],bool) {
    if !domain.valid()||admitMember==nil||vectorSame==nil||memberSame==nil||memberHash==nil||memberEqual==nil{return nil,false}
    // Technical admission is independent from whether the source happens
    // to ask for hashing. Compact Map/Set1-4 and duplicate replacement can
    // leave an unsupported member unexamined by hash/equality. Validate every
    // original member, including subsequently overwritten duplicates, through
    // the caller's non-effectful actual source-product descriptor first.
    for _,m:=range members{if !admitMember(m){return nil,false}}
    nmp:=make([]scalachamp.MapEntry[MemberNameReference,M],0,len(members))
    for _,m:=range members{
        n,ok:=ExtractMemberNameReference(m);if !ok{return nil,false}
        nmp=append(nmp,scalachamp.MapEntry[MemberNameReference,M]{Key:n,Value:m})
    }
    groups,ok:=advancedMemberInitGroups(nmp,domain,vectorSame,memberSame);if !ok{return nil,false}
    internal,ok:=advancedMemberInitFinal(groups,memberHash,memberEqual);if !ok{return nil,false}
    return &PreparedAdvancedMemberSet[M]{internal:internal,duplicates:groups.dups,domain:domain},true
}

// PrepareEmptyAdvancedMemberSet is the source empty constructor, not
// init(Vector.empty): a fresh AdvancedMemberSet with generic Map.empty
// and Set.empty. Both empty collections share the generation's exact Ops;
// no key or value callback is evaluated by either empty factory.
func PrepareEmptyAdvancedMemberSet[M st.TypeMember](domain *PreparedMemberNameDomain[M]) (*PreparedAdvancedMemberSet[M],bool) {
    if !domain.valid(){return nil,false}
    internal,ok:=scalachamp.EmptyMap(domain.records,scalachamp.SmallMapFactory)
    if !ok{return nil,false}
    duplicates,ok:=scalachamp.Empty(domain.names,scalachamp.SetFactory)
    if !ok{return nil,false}
    return &PreparedAdvancedMemberSet[M]{internal:internal,duplicates:duplicates,domain:domain},true
}
