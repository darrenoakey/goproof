// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AdvancedMemberSet.scala baa53cceb32035d0edf36bad9f132a92a16d8d06,
// init's distinct.map(n => n -> (member(n), Vector.empty[MemberPath], 0)).toMap.
// Scala 2.13.18 Map.GenKeySet, immutable.Map.ImmutableKeySet, Set.from and
// MurmurHash3 tuple/product/Vector hashes. No active AdvancedMemberSet wiring.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// The source creates fresh boxed Tuple2 and Tuple3 objects. Native pointers
// represent those particular constructor allocations, not member identity.
// Record's Path and Length are exactly the empty-vector/zero init fields.
type advancedMemberInitTuple[M st.TypeMember] struct {
    name MemberNameReference
    record *Record[M]
}

func advancedMemberInitTupleOps[M st.TypeMember](memberHash func(M)(uint32,bool),memberEqual func(M,M)(bool,bool)) (*scalachamp.Ops[*advancedMemberInitTuple[M]],bool) {
    if memberHash==nil||memberEqual==nil{return nil,false}
    admissible:=func(x *advancedMemberInitTuple[M])bool{
        return x!=nil&&x.record!=nil&&x.record.sourceRecordKnown()&&len(x.record.Path)==0&&x.record.Length==0&&x.name.valid()
    }
    return scalachamp.NewOps(
        func(x *advancedMemberInitTuple[M])(uint32,bool){
            if !admissible(x){return 0,false}
            name,ok:=x.name.Hash();if !ok{return 0,false}
            member,ok:=memberHash(x.record.Member);if !ok{return 0,false}
            record,ok:=util.ScalaCaseClassValueHash("Tuple3",member,util.ScalaVectorValueHash(nil),0);if !ok{return 0,false}
            return util.ScalaCaseClassValueHash("Tuple2",name,record)
        },
        func(a,b *advancedMemberInitTuple[M])(bool,bool){
            if !admissible(a)||!admissible(b){return false,false}
            if a==b{return true,true}
            equal,known:=a.name.Equal(b.name);if !known{return false,false};if !equal{return false,true}
            if a.record==b.record{return true,true}
            return memberEqual(a.record.Member,b.record.Member)
        },
        func(a,b *advancedMemberInitTuple[M])(bool,bool){
            if !admissible(a)||!admissible(b){return false,false}
            return a==b,true
        },
    )
}

// advancedMemberInitFinal computes the actual last source phase, not a
// sorted-key approximation. The prior groups map is the actual HashMap
// returned by groupBy, and its keySet's iterator is its keysIterator. The
// inherited immutable Set map factory is the generic Set, not HashSet.
// The Set builder receives each newly constructed Tuple2 before the next
// key is fetched. Then toMap traverses that resulting Set, with its own
// compact/CHAMP promotion and hash order. No native Go map iteration occurs.
// All callbacks require an admitted source member domain; no fake hash for
// a missing member product is permitted. False means technical unavailability.
func advancedMemberInitFinal[M st.TypeMember](prior advancedMemberGroups[M],memberHash func(M)(uint32,bool),memberEqual func(M,M)(bool,bool)) (scalachamp.Map[MemberNameReference,*Record[M]],bool) {
    var zero scalachamp.Map[MemberNameReference,*Record[M]]
    if !prior.domain.valid()||!prior.groups.Valid()||prior.groups.Factory()!=scalachamp.HashMapFactory||!prior.member.Valid()||!prior.dups.Valid(){return zero,false}
    tupleOps,ok:=advancedMemberInitTupleOps(memberHash,memberEqual);if !ok{return zero,false}
    tupleBuilder,ok:=scalachamp.NewBuilder(tupleOps,scalachamp.SetFactory);if !ok{return zero,false}
    if !prior.groups.Each(func(group scalachamp.MapEntry[MemberNameReference,[]MemberNameReference])bool{
        name:=group.Key
        member,found,known:=prior.member.Get(name)
        if !known||!found{return false}
        record,ok:=newPreparedSourceRecord(member,sourceMemberPathEmpty(),0);if !ok{return false}
        return tupleBuilder.Add(&advancedMemberInitTuple[M]{name:name,record:record})
    }){return zero,false}
    // The source Tuple3 references are owned by the just-completed set.
    // toMap preserves these references; no structural reference guess.
    builder,ok:=scalachamp.NewMapBuilder(prior.domain.records,scalachamp.SmallMapFactory);if !ok{return zero,false}
    if !tupleBuilder.Result().Each(func(x *advancedMemberInitTuple[M])bool{
        return builder.Add(x.name,x.record)
    }){return zero,false}
    return builder.Result(),true
}

// The boxed source Tuple3 reference law is the same for init's toMap
// and the direct empty map; no structural reference guess.
func preparedMemberRecordOps[M st.TypeMember](names *scalachamp.Ops[MemberNameReference]) (*scalachamp.MapOps[MemberNameReference,*Record[M]],bool) {
    return scalachamp.NewMapOps(names,func(a,b *Record[M])(bool,bool){
        if a==nil||b==nil{return false,false}
        return a==b,true
    })
}
