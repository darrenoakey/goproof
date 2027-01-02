// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra InterfaceEncoding.scala:622–631. Actual interface-family
// nodes, retained source Set stages through the original concat. No graph
// publication or ordinary fallback before the remaining source stages.
package interfaces

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/theory"
    gutil "gobra-direct/util"
)

type scopedFamilyUnimplementedPair struct{
    member *in.MPredicate
    itf *in.InterfaceT
}

func scopedFamilyUnimplementedPairHash(p *scopedFamilyUnimplementedPair)(uint32,bool){
    if p==nil{return 0,false}
    member,known:=in.ScopedCGMemberHash(p.member)
    if !known{return 0,false}
    itf,known:=in.ScopedSourceInternalTypeHash(p.itf)
    if !known{return 0,false}
    return gutil.ScalaCaseClassValueHash("Tuple2",member,itf)
}
func scopedFamilyUnimplementedPairEqual(a,b *scopedFamilyUnimplementedPair)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,known:=in.ScopedCGMemberEqual(a.member,b.member)
    if !known||!same{return same,known}
    return in.ScopedSourceInternalTypeEqual(a.itf,b.itf)
}

// All separate Set.map and collect stages retain the dynamic source
// iterableFactory. Source getMPredicates.values.toSet starts from the
// generic Set factory and its actual map-value iteration order.
func scopedFamilyInterfaceNodes(table *in.LookupTable)(scalachamp.Set[*scopedFamilyInterfaceNode],bool){
    var zero scalachamp.Set[*scopedFamilyInterfaceNode]
    implemented,ops,known:=scopedFamilyImplementedNodes(table)
    if !known{return zero,false}
    interfacesOps,known:=scalachamp.NewOps(
        func(t *in.InterfaceT)(uint32,bool){return in.ScopedSourceInternalTypeHash(t)},
        func(a,b *in.InterfaceT)(bool,bool){return in.ScopedSourceInternalTypeEqual(a,b)},
        func(a,b *in.InterfaceT)(bool,bool){return in.ScopedSourceInternalTypeSame(a,b)})
    if !known{return zero,false}
    itfs,known:=scalachamp.NewBuilder(interfacesOps,implemented.Factory())
    if !known||!implemented.Each(func(p *scopedFamilyInterfaceNode)bool{
        return itfs.Add(p.itf.WithAddressability(theory.Exclusive).(*in.InterfaceT))
    }){return zero,false}
    implementedItfs:=itfs.Result()
    memberOps,known:=scalachamp.NewOps(
        func(m in.MPredicateLikeMember)(uint32,bool){return in.ScopedCGMemberHash(m)},
        func(a,b in.MPredicateLikeMember)(bool,bool){return in.ScopedCGMemberEqual(a,b)},
        func(a,b in.MPredicateLikeMember)(bool,bool){return in.ScopedCGMemberSame(a,b)})
    if !known{return zero,false}
    members,known:=scalachamp.NewBuilder(memberOps,scalachamp.SetFactory)
    if !known{return zero,false}
    // Source table selection was established by implemented nodes above;
    // the existing value projection uses its retained source Map only.
    if !members.AddValues(table.GetMPredicates()){return zero,false}
    memberSet:=members.Result()

    pairOps,known:=scalachamp.NewOps(scopedFamilyUnimplementedPairHash,scopedFamilyUnimplementedPairEqual,
        func(a,b *scopedFamilyUnimplementedPair)(bool,bool){return a!=nil&&b!=nil&&a==b,a!=nil&&b!=nil})
    if !known{return zero,false}
    pairs,known:=scalachamp.NewBuilder(pairOps,memberSet.Factory())
    if !known||!memberSet.Each(func(member in.MPredicateLikeMember)bool{
        m,selected:=member.(*in.MPredicate)
        if !selected{return true}
        if m==nil||m.Receiver==nil{return true}
        itf,selected:=m.Receiver.Typ_.(*in.InterfaceT)
        if !selected{return true}
        if itf==nil{return true}
        // The source guard and tuple body each call withAddressability:
        // do not reuse the occurrence created for contains.
        found,known:=implementedItfs.Contains(itf.WithAddressability(theory.Exclusive).(*in.InterfaceT))
        if !known{return false}
        if found{return true}
        return pairs.Add(&scopedFamilyUnimplementedPair{m,itf.WithAddressability(theory.Exclusive).(*in.InterfaceT)})
    }){return zero,false}
    collected:=pairs.Result()
    unimplemented,known:=scalachamp.NewBuilder(ops,collected.Factory())
    if !known||!collected.Each(func(p *scopedFamilyUnimplementedPair)bool{
        // Fresh implicit Ordering.ordered[Type] and empty TreeSet for
        // each selected source map callback.
        order,known:=scalasorted.NewOps(in.ScopedSourceInternalTypeSame,in.SourceInternalTypeCompare)
        if !known{return false}
        empty,known:=scalasorted.FromSeq([]in.Type(nil),order)
        if !known{return false}
        return unimplemented.Add(&scopedFamilyInterfaceNode{p.member.Name,p.itf,empty})
    }){return zero,false}
    result,_,known:=scalachamp.Concat(implemented,unimplemented.Result())
    return result,known
}
