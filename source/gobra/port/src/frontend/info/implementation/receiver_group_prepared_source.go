// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra MemberResolution.scala receiverMethodSetMap and
// receiverPredicateSetMap; AdvancedMemberSet.scala init
// at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant, owner-free composition. The owner supplies the already collected
// source Vector and exact receiver discriminator; no TypeInfo scope acquired.
package implementation

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/viper/deps/scalachamp"
)

func preparedReceiverKeyOps() (*scalachamp.Ops[st.Type],bool) {
    return scalachamp.NewOps(
        func(t st.Type)(uint32,bool){h,ok:=scalaPrimitiveReceiverHash(t);return uint32(h),ok},
        scalaPrimitiveReceiverEqual,
        func(a,b st.Type)(bool,bool){
            // All admitted carriers are the concrete DeclaredT,
            // ActualPointerT and GhostPointerT native pointer objects.
            if _,ok:=scalaPrimitiveReceiverDescribe(a);!ok{return false,false}
            if _,ok:=scalaPrimitiveReceiverDescribe(b);!ok{return false,false}
            return a==b,true
        },
    )
}
func preparedMethodMemberAdmitted(m st.TypeMember) bool {
    _,ok:=scalaMethodMemberDescribe(m)
    return ok
}
func preparedMethodMemberNativeReference(m st.TypeMember) (any,bool) {
    switch x:=m.(type){
    case *st.MethodImpl:return x,x!=nil
    case *st.MPredicateImpl:return x,x!=nil
    case *st.MethodSpec:return x,x!=nil
    case *st.MPredicateSpec:return x,x!=nil
    case *st.BuiltInMethod:return x,x!=nil
    case *st.BuiltInMPredicate:return x,x!=nil
    default:return nil,false
    }
}
func preparedMethodMemberSame(a,b st.TypeMember) (bool,bool) {
    l,lok:=preparedMethodMemberNativeReference(a);r,rok:=preparedMethodMemberNativeReference(b)
    return lok&&rok&&l==r,lok&&rok
}

// Both the local grouped vector and the selected builtin vector enter the
// same source AdvancedMemberSet.init. Every actual member must be admitted
// before any result can be returned. Actual source-name references are
// extracted inside init. A native slice cannot prove source Vector identity;
// any unexpected request for that identity still refuses.
func prepareMethodMemberSet(domain *resolution.PreparedMemberNameDomain[st.TypeMember],members []st.TypeMember) (*resolution.PreparedAdvancedMemberSet[st.TypeMember],bool) {
    return resolution.PrepareAdvancedMemberSet(domain,members,preparedMethodMemberAdmitted,
        func([]resolution.MemberNameReference,[]resolution.MemberNameReference)(bool,bool){return false,false},
        preparedMethodMemberSame,scalaMethodMemberHash,scalaMethodMemberEqual)
}

// A prepared receiver map retains its exact name-domain provenance even
// when no receiver key is present. Unknown/foreign generation is not absence.
type scopedPreparedReceiverMap struct {
    internal scalachamp.Map[st.Type,*resolution.PreparedAdvancedMemberSet[st.TypeMember]]
    domain *resolution.PreparedMemberNameDomain[st.TypeMember]
}

// prepareReceiverGroupMap is the exact already-collected Vector.groupBy
// (key).transform((_, members) => AdvancedMemberSet.init(members)).
// Member output is widened to the original TypeMember element domain without
// replacing the concrete member references. The result is a prepared
// HashMap of prepared AdvancedMemberSet values, not a live receiver map.
// The second bool reports erased-reference reuse for an empty transform.
func prepareReceiverGroupMap[M st.TypeMember](domain *resolution.PreparedMemberNameDomain[st.TypeMember],members []M,key func(M)(st.Type,bool)) (scopedPreparedReceiverMap,bool,bool) {
    var zero scopedPreparedReceiverMap
    if domain==nil{return zero,false,false}
    // Before any source discriminator, admit the concrete source member
    // carriers and owners, not a precomputed AST structural descriptor.
    // Nested hash/equality is demanded only by the original collection
    // operations, preserving their compact and source callback order.
    // This boundary is technical, not a source diagnostic.
    for _,m:=range members{if !preparedMethodMemberAdmitted(m){return zero,false,false}}
    keys,ok:=preparedReceiverKeyOps();if !ok{return zero,false,false}

    // groupBy's mutable emission contains only one Vector per equal receiver.
    // Its immutable Updated does not ask reference identity of equal values
    // on the admitted input. A slice cannot prove a source Vector's identity:
    // explicitly refuse if a future altered path requests it.
    groupOps,ok:=scalachamp.NewMapOps(keys,func([]M,[]M)(bool,bool){return false,false})
    if !ok{return zero,false,false}
    grouped,ok:=scalachamp.GroupByVector(members,groupOps,key)
    if !ok{return zero,false,false}

    resultOps,ok:=scalachamp.NewMapOps(keys,func(a,b *resolution.PreparedAdvancedMemberSet[st.TypeMember])(bool,bool){
        if a==nil||b==nil{return false,false}
        return a==b,true
    })
    if !ok{return zero,false,false}
    transformed,reused,known:=scalachamp.MapTransform(grouped,resultOps,
        func(_ st.Type,ms []M)(*resolution.PreparedAdvancedMemberSet[st.TypeMember],bool){
            widened:=make([]st.TypeMember,len(ms))
            for i,m:=range ms{widened[i]=m}
            return prepareMethodMemberSet(domain,widened)
        },
        // Every successful AdvancedMemberSet.init constructs a nonnull new
        // instance of a class disjoint from the prior nonnull Vector class.
        // Both reference comparisons are therefore false, independently of
        // native slice/boxed representation. Empty transform can reuse map.
        func(*resolution.PreparedAdvancedMemberSet[st.TypeMember],[]M)(bool,bool){return false,true},
        func([]M,*resolution.PreparedAdvancedMemberSet[st.TypeMember])(bool,bool){return false,true},
    )
    if !known{return zero,false,false}
    return scopedPreparedReceiverMap{internal:transformed,domain:domain},reused,true
}
