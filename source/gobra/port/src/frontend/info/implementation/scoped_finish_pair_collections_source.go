// Source: Gobra GhostMemberTyping.scala wellImplementationProofs,
// groupedProofs2, requiredImplMethAndSuperMeth and missingImplMethAndSuperMeth.
// Exact admitted Scala Tuple2, Vector and factory-sensitive collection
// phases. Actual proof source callback wiring remains a separate step.
package implementation

import "gobra-direct/viper/deps/scalachamp"
import "gobra-direct/util"

// Each pointer is an actual fresh source (MethodImpl,MethodSpec) Tuple2,
// not a native member object or an interned product value. Their member
// constructor laws were independently admitted in the receiver family.
func admitScopedFinishPair(p *scopedFinishPair)bool{
    return p!=nil&&p.impl!=nil&&p.spec!=nil&&
        preparedMethodMemberAdmitted(p.impl)&&preparedMethodMemberAdmitted(p.spec)
}
func scopedFinishPairHash(p *scopedFinishPair)(uint32,bool){
    if !admitScopedFinishPair(p){return 0,false}
    impl,ok:=scalaMethodMemberHash(p.impl);if !ok{return 0,false}
    spec,ok:=scalaMethodMemberHash(p.spec);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",impl,spec)
}
func scopedFinishPairEqual(a,b *scopedFinishPair)(bool,bool){
    if !admitScopedFinishPair(a)||!admitScopedFinishPair(b){return false,false}
    if a==b{return true,true}
    eq,ok:=scalaMethodMemberEqual(a.impl,b.impl);if !ok||!eq{return eq,ok}
    return scalaMethodMemberEqual(a.spec,b.spec)
}
var scopedFinishPairOps=func()*scalachamp.Ops[*scopedFinishPair]{
    ops,ok:=scalachamp.NewOps(scopedFinishPairHash,scopedFinishPairEqual,
        func(a,b *scopedFinishPair)(bool,bool){
            if !admitScopedFinishPair(a)||!admitScopedFinishPair(b){return false,false}
            return a==b,true
        })
    if !ok{panic("invalid scoped finish pair product law")}
    return ops
}()

// Source groupedProofs2 retains a Map[(MethodImpl,MethodSpec),
// Vector[(Type,InterfaceT)]]. Each step's x is instead a Map to one demand
// tuple. Source tuple and key objects retain their actual references.
type scopedPreparedFinishGroupedMap = scalachamp.Map[*scopedFinishPair,[]*scopedProofDemandTuple]
type scopedPreparedFinishXEntry struct{
    pair *scopedFinishPair
    demand *scopedProofDemandTuple
}
type scopedPreparedFinishGroupBinding struct{
    pair *scopedFinishPair
    proves []*scopedProofDemandTuple
}

func scopedFinishDemandVectorAdmitted(v []*scopedProofDemandTuple)bool{
    for _,x:=range v{if !admitScopedProofDemandTuple(x){return false}}
    return true
}
func scopedFinishDemandVectorHash(v []*scopedProofDemandTuple)(uint32,bool){
    hashes:=make([]uint32,0,len(v))
    for _,x:=range v{h,ok:=scopedProofDemandTupleHash(x);if !ok{return 0,false};hashes=append(hashes,h)}
    return util.ScalaVectorValueHash(hashes),true
}
func scopedFinishDemandVectorEqual(a,b []*scopedProofDemandTuple)(bool,bool){
    if !scopedFinishDemandVectorAdmitted(a)||!scopedFinishDemandVectorAdmitted(b){return false,false}
    if len(a)!=len(b){return false,true}
    for i,x:=range a{eq,ok:=scopedProofDemandTupleEqual(x,b[i]);if !ok||!eq{return eq,ok}}
    return true,true
}
func admitScopedPreparedGroupBinding(x *scopedPreparedFinishGroupBinding)bool{
    return x!=nil&&admitScopedFinishPair(x.pair)&&scopedFinishDemandVectorAdmitted(x.proves)
}
func scopedPreparedGroupBindingHash(x *scopedPreparedFinishGroupBinding)(uint32,bool){
    if !admitScopedPreparedGroupBinding(x){return 0,false}
    pair,ok:=scopedFinishPairHash(x.pair);if !ok{return 0,false}
    vec,ok:=scopedFinishDemandVectorHash(x.proves);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",pair,vec)
}
func scopedPreparedGroupBindingEqual(a,b *scopedPreparedFinishGroupBinding)(bool,bool){
    if !admitScopedPreparedGroupBinding(a)||!admitScopedPreparedGroupBinding(b){return false,false}
    if a==b{return true,true}
    eq,ok:=scopedFinishPairEqual(a.pair,b.pair);if !ok||!eq{return eq,ok}
    return scopedFinishDemandVectorEqual(a.proves,b.proves)
}

func scopedPreparedFinishGroupMapOps()(*scalachamp.MapOps[*scopedFinishPair,[]*scopedProofDemandTuple],bool){
    // Vector contents and tuple products are known; a native slice has no
    // certified JVM Vector reference identity. Map.toMap's builder never
    // needs this comparison; unexpected use is explicitly unknown.
    return scalachamp.NewMapOps(scopedFinishPairOps,func([]*scopedProofDemandTuple,[]*scopedProofDemandTuple)(bool,bool){return false,false})
}
func scopedPreparedFinishEmptyGrouped() (scopedPreparedFinishGroupedMap,bool){
    var zero scopedPreparedFinishGroupedMap
    ops,ok:=scopedPreparedFinishGroupMapOps();if !ok{return zero,false}
    return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
}

// Source fold step for nonempty provided proof bodies:
// x=...flatMap(...).toMap; (res.keySet ++ x.keySet).map(k =>
// k -> (res.getOrElse(k,Vector.empty) ++ x.get(k))).toMap.
// The caller has already evaluated every original getMember pair in the
// source methods Vector; this phase starts with those actual fresh tuples.
func scopedPreparedFinishGroupedStep(res scopedPreparedFinishGroupedMap,entries []scopedPreparedFinishXEntry) (scopedPreparedFinishGroupedMap,bool){
    var zero scopedPreparedFinishGroupedMap
    if !res.Valid(){return zero,false}
    if !res.Each(func(e scalachamp.MapEntry[*scopedFinishPair,[]*scopedProofDemandTuple])bool{
        return admitScopedFinishPair(e.Key)&&scopedFinishDemandVectorAdmitted(e.Value)
    }){return zero,false}
    for _,e:=range entries{
        if !admitScopedFinishPair(e.pair)||!admitScopedProofDemandTuple(e.demand){return zero,false}
    }
    xops,ok:=scalachamp.NewMapOps(scopedFinishPairOps,func(a,b *scopedProofDemandTuple)(bool,bool){
        if !admitScopedProofDemandTuple(a)||!admitScopedProofDemandTuple(b){return false,false};return a==b,true
    })
    if !ok{return zero,false}
    xb,ok:=scalachamp.NewMapBuilder(xops,scalachamp.SmallMapFactory)
    if !ok{return zero,false}
    for _,e:=range entries{if !xb.Add(e.pair,e.demand){return zero,false}}
    x:=xb.Result()

    // Both source keySet operands are immutable Map key views (or empty);
    // concat's generic Set.from iterates left then right and promotes as
    // a SetBuilder, not repeated immutable incl or plain Go map ordering.
    kb,ok:=scalachamp.NewBuilder(scopedFinishPairOps,scalachamp.SetFactory)
    if !ok{return zero,false}
    if !res.Each(func(e scalachamp.MapEntry[*scopedFinishPair,[]*scopedProofDemandTuple])bool{return kb.Add(e.Key)})||
        !x.Each(func(e scalachamp.MapEntry[*scopedFinishPair,*scopedProofDemandTuple])bool{return kb.Add(e.Key)}){return zero,false}
    keys:=kb.Result()
    bindings,ok:=scalachamp.NewOps(scopedPreparedGroupBindingHash,scopedPreparedGroupBindingEqual,
        func(a,b *scopedPreparedFinishGroupBinding)(bool,bool){
            if !admitScopedPreparedGroupBinding(a)||!admitScopedPreparedGroupBinding(b){return false,false}
            return a==b,true
        })
    if !ok{return zero,false}
    mb,ok:=scalachamp.NewBuilder(bindings,keys.Factory())
    if !ok{return zero,false}
    if !keys.Each(func(k *scopedFinishPair)bool{
        left,known:=res.GetOrElse(k,func()([]*scopedProofDemandTuple,bool){return nil,true})
        if !known{return false}
        right,present,known:=x.Get(k)
        if !known{return false}
        proves:=left
        if present{
            // Preserve left vector content and immutable original tuple
            // references; append exactly the Option's single present value.
            proves=make([]*scopedProofDemandTuple,len(left),len(left)+1)
            copy(proves,left)
            proves=append(proves,right)
        }
        return mb.Add(&scopedPreparedFinishGroupBinding{pair:k,proves:proves})
    }){return zero,false}
    // Source map of the mapped Set uses generic immutable Map.from, not
    // the keys Set factory or res.size. No empty-x shortcut is substituted.
    ops,ok:=scopedPreparedFinishGroupMapOps();if !ok{return zero,false}
    out,ok:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !ok||!mb.Result().Each(func(e *scopedPreparedFinishGroupBinding)bool{return out.Add(e.pair,e.proves)}){return zero,false}
    return out.Result(),true
}

func scopedPreparedFinishRequiredPairs(required scalachamp.Set[*scopedProofDemandTuple],
    collect func(*scopedProofDemandTuple)([]*scopedFinishPair,bool),
) (scalachamp.Set[*scopedFinishPair],bool) {
    var zero scalachamp.Set[*scopedFinishPair]
    if !required.Valid()||collect==nil{return zero,false}
    // allRequiredImplements.flatMap: insert each actual per-demand Vector
    // of accepted fresh method-pair tuples before evaluating the next demand.
    return scalachamp.FlatMap(required,scopedFinishPairOps,func(d *scopedProofDemandTuple)(scalachamp.Batch[*scopedFinishPair],bool){
        if !admitScopedProofDemandTuple(d){return scalachamp.Batch[*scopedFinishPair]{},false}
        pairs,ok:=collect(d)
        if !ok{return scalachamp.Batch[*scopedFinishPair]{},false}
        for _,pair:=range pairs{if !admitScopedFinishPair(pair){return scalachamp.Batch[*scopedFinishPair]{},false}}
        return scalachamp.Values(pairs),true
    })
}

func scopedPreparedFinishMissingPairs(required scalachamp.Set[*scopedFinishPair],grouped scopedPreparedFinishGroupedMap) (scalachamp.Set[*scopedFinishPair],bool) {
    var zero scalachamp.Set[*scopedFinishPair]
    if !required.Valid()||!grouped.Valid(){return zero,false}
    // Original requiredImplMethAndSuperMeth.filter(!groupedProofs2.contains).
    // Retain actual source filter traversal and result factory/root shape.
    return required.Filter(func(pair *scopedFinishPair)(bool,bool){
        present,known:=grouped.Contains(pair)
        return !present,known
    },false)
}
