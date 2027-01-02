// Pinned Gobra Desugar.scala:93–119,308–369. Dormant actual local
// builtin Map registration and four independent category dedup maps.
package desugar

import (
    in "gobra-direct/ast/ast_internal"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

type scopedBuiltinMap struct{
    owner *scopedLocalMemberMaps
    members scalachamp.Map[*in.ScopedSourceBuiltInKey,in.BuiltInMember]
}
func scopedBuiltinKeyOps()*scalachamp.Ops[*in.ScopedSourceBuiltInKey]{
    ops,ok:=scalachamp.NewOps(in.ScopedSourceBuiltInKeyHash,in.ScopedSourceBuiltInKeyEqual,in.ScopedSourceBuiltInKeySame)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source builtin key operations"})}
    return ops
}
func scopedBuiltinMapOps[V any](same func(V,V)(bool,bool))*scalachamp.MapOps[*in.ScopedSourceBuiltInKey,V]{
    ops,ok:=scalachamp.NewMapOps(scopedBuiltinKeyOps(),same)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source builtin map operations"})}
    return ops
}
func newScopedBuiltinMap(d *desugarer)*scopedBuiltinMap{
    d.scopedMembers.require(d)
    members,ok:=scalachamp.EmptyMap(scopedBuiltinMapOps(in.ScopedSourceBuiltinMemberSame),scalachamp.SmallMapFactory)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source builtin Map.empty"})}
    return &scopedBuiltinMap{owner:d.scopedMembers,members:members}
}
func (m *scopedBuiltinMap) require(d *desugarer){
    if m==nil||d==nil||m.owner!=d.scopedMembers||d.scopedBuiltIns!=m{
        panic(scopedLoweringAttributionUnavailable{stage:"source builtin map owner"})
    }
    m.owner.require(d)
}

// Source erased Map.collect pattern matches every actual typed entry,
// building a fresh key Tuple2 from its original tag and Vector. Only a
// miss creates a new member and updates the original variable Map.
func scopedBuiltinMemberProxy[M in.BuiltInMember](d *desugarer,tag st.BuiltInMemberTag,args []in.Type,create func()M) M{
    m:=d.scopedBuiltIns
    m.require(d)
    ops:=scopedBuiltinMapOps(in.ScopedSourceBuiltinMemberSame)
    filtered,ok:=scalachamp.NewMapBuilder(ops,m.members.Factory())
    if !ok||!m.members.Each(func(e scalachamp.MapEntry[*in.ScopedSourceBuiltInKey,in.BuiltInMember])bool{
        return filtered.Add(in.CopyScopedSourceBuiltInKey(e.Key),e.Value)
    }){panic(scopedLoweringAttributionUnavailable{stage:"source builtin local Map.collect"})}
    value,found,known:=filtered.Result().Get(in.NewScopedSourceBuiltInKey(tag,args))
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"source builtin local Map.getOrElse"})}
    if found{
        result,ok:=value.(M);if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source builtin erased result cast"})}
        return result
    }
    result:=create()
    if _,known:=in.ScopedSourceBuiltinMemberSame(result,result);!known{
        panic(scopedLoweringAttributionUnavailable{stage:"source builtin concrete member"})
    }
    scopedMemberPut[*in.ScopedSourceBuiltInKey,in.BuiltInMember](&m.members,in.NewScopedSourceBuiltInKey(tag,args),result)
    return result
}

// The outer actual source res is an ordered Seq of category-collected
// maps. Its flatMap(_.toSeq) sequence and each group builder are projected
// to ordered slices only at the immediate groupMap/toSet boundary; no
// List/Vector identity is exposed or used by this consumer. GroupMapVector
// supplies exactly the same mutable HashMap key/foreach construction and
// ordered per-group occurrences. No early dedup or map iteration sort.
func scopedCombineBuiltinCategory[M in.BuiltInMember,P in.Proxy,V any](
    ds []*desugarer,a *scopedLoweringAttribution,
    project func(M)(P,V),outOps *scalachamp.MapOps[P,V],
) (scalachamp.Map[P,V],bool){
    var zero scalachamp.Map[P,V]
    if a==nil||a.scope==nil||a.generation==nil||project==nil||outOps==nil{return zero,false}
    same:=func(x,y M)(bool,bool){return in.ScopedSourceBuiltinMemberSame(x,y)}
    filteredOps:=scopedBuiltinMapOps(same)
    collected:=make([]scalachamp.Map[*in.ScopedSourceBuiltInKey,M],0,len(ds))
    // All category collects finish before the source flatten traversal.
    for _,d:=range ds{
        if d==nil||d.scopedAttribution!=a||d.scopedBuiltIns==nil{return zero,false}
        m:=d.scopedBuiltIns;m.require(d)
        b,ok:=scalachamp.NewMapBuilder(filteredOps,m.members.Factory())
        if !ok||!m.members.Each(func(e scalachamp.MapEntry[*in.ScopedSourceBuiltInKey,in.BuiltInMember])bool{
            v,ok:=e.Value.(M) // actual ClassTag category test
            if !ok{return true}
            return b.Add(e.Key,v) // retain original tag/args key object
        }){return zero,false}
        collected=append(collected,b.Result())
    }
    entries:=make([]scalachamp.MapEntry[*in.ScopedSourceBuiltInKey,M],0)
    for _,m:=range collected{
        if !m.Each(func(e scalachamp.MapEntry[*in.ScopedSourceBuiltInKey,M])bool{entries=append(entries,e);return true}){return zero,false}
    }
    groupedOps:=scopedBuiltinMapOps(func(x,y []M)(bool,bool){return false,false}) // distinct emitted keys; no native slice identity witness
    grouped,ok:=scalachamp.GroupMapVector(entries,groupedOps,
        func(e scalachamp.MapEntry[*in.ScopedSourceBuiltInKey,M])(*in.ScopedSourceBuiltInKey,bool){return e.Key,true},
        func(e scalachamp.MapEntry[*in.ScopedSourceBuiltInKey,M])(M,bool){return e.Value,true})
    if !ok{return zero,false}
    valueOps,ok:=scalachamp.NewOps(
        func(v M)(uint32,bool){return in.ScopedSourceBuiltinMemberHash(v)},
        func(x,y M)(bool,bool){return in.ScopedSourceBuiltinMemberEqual(x,y)},same)
    if !ok{return zero,false}
    builder,ok:=scalachamp.NewMapBuilder(outOps,grouped.Factory())
    if !ok{return zero,false}
    if !grouped.Each(func(e scalachamp.MapEntry[*in.ScopedSourceBuiltInKey,[]M])bool{
        if len(e.Value)==0{
            // Original violation message needs actual Scala Tuple/Node
            // formatted string; never invent it from native display.
            panic(scopedLoweringAttributionUnavailable{stage:"source builtin empty group violation formatting"})
        }
        set,ok:=scalachamp.NewBuilder(valueOps,scalachamp.SetFactory)
        if !ok||!set.AddValues(e.Value){return false}
        unique:=set.Result()
        if unique.Len()!=1{
            // Original uniqueness condition is exact; its lazy error
            // rendering requires source Node/Set/Tuple formatting.
            panic(scopedLoweringAttributionUnavailable{stage:"source builtin nonunique group violation formatting"})
        }
        var member M
        if !unique.Each(func(v M)bool{member=v;return true}){return false}
        proxy,value:=project(member) // actual retained member.name
        return builder.Add(proxy,value)
    }){return zero,false}
    return builder.Result(),true
}

// Four source category calls, independently usable in the actual source
// methods/functions/mpredicates/fpredicates evaluation order. The
// combined LookupTable and member-value concat sequencing are lead-owned.
// Caller passes the exact shared typed MapOps domain used by corresponding
// ordinary combined map, so future native CHAMP concat can retain identities.
func scopedCombinedBuiltinMethods(ds []*desugarer,a *scopedLoweringAttribution,ops *scalachamp.MapOps[*in.MethodProxy,in.MethodLikeMember])(scalachamp.Map[*in.MethodProxy,in.MethodLikeMember],bool){
    return scopedCombineBuiltinCategory(ds,a,func(v *in.BuiltInMethod)(*in.MethodProxy,in.MethodLikeMember){return v.Name,v},ops)
}
func scopedCombinedBuiltinFunctions(ds []*desugarer,a *scopedLoweringAttribution,ops *scalachamp.MapOps[*in.FunctionProxy,in.FunctionLikeMember])(scalachamp.Map[*in.FunctionProxy,in.FunctionLikeMember],bool){
    return scopedCombineBuiltinCategory(ds,a,func(v *in.BuiltInFunction)(*in.FunctionProxy,in.FunctionLikeMember){return v.Name,v},ops)
}
func scopedCombinedBuiltinMPredicates(ds []*desugarer,a *scopedLoweringAttribution,ops *scalachamp.MapOps[*in.MPredicateProxy,in.MPredicateLikeMember])(scalachamp.Map[*in.MPredicateProxy,in.MPredicateLikeMember],bool){
    return scopedCombineBuiltinCategory(ds,a,func(v *in.BuiltInMPredicate)(*in.MPredicateProxy,in.MPredicateLikeMember){return v.Name,v},ops)
}
func scopedCombinedBuiltinFPredicates(ds []*desugarer,a *scopedLoweringAttribution,ops *scalachamp.MapOps[*in.FPredicateProxy,in.FPredicateLikeMember])(scalachamp.Map[*in.FPredicateProxy,in.FPredicateLikeMember],bool){
    return scopedCombineBuiltinCategory(ds,a,func(v *in.BuiltInFPredicate)(*in.FPredicateProxy,in.FPredicateLikeMember){return v.Name,v},ops)
}
