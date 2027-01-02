// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Info.scala:145-165,340-351; TypeInfoImpl.scala:162,166-174;
// StatsCollector.scala:265-278; Desugar.scala:39-58. Scala 2.13.18 retained Map and Set domain.
// Dormant source prerequisite: no event, projection or holder is activated.
package implementation

import (
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/viper/deps/scalachamp"
)

// The concrete owner retains the actual successful source Map in its
// immutable constructor provenance. Native lookup is a projection, not
// a source traversal; verify the exact retained concrete value identities
// and generation, without recursively re-entering readiness.
func scopedSourceDependencyProjectionMatches(provenance *info.ScopedRewrittenTaskProvenance,
    deps map[frontend.AbstractImport]info.ExternalTypeInfo,generation *info.ScopedTypeInfoGenerationID,
) bool {
    source,ok:=provenance.SourceDependencies()
    if !ok||generation==nil||!provenance.MatchesDependencyKeys(deps){return false}
    return source.Each(func(entry scalachamp.MapEntry[frontend.AbstractImport,info.ExternalTypeInfo])bool{
        actual,ok:=entry.Value.(*TypeInfoImpl)
        projection,concrete:=deps[entry.Key].(*TypeInfoImpl)
        return ok&&concrete&&actual!=nil&&projection==actual&&actual.scopedOwner!=nil&&
            actual.scopedOwner.cacheGeneration==generation
    })
}

// TypeInfoImpl.scala:162,166–174 reads dependentTypeInfo.values. Traverse
// the actual retained source immutable map, including its promoted CHAMP
// order and duplicate key replacement. No source reconstruction or cap.
func scopedStatsDirectOwners(t *TypeInfoImpl, generation *info.ScopedTypeInfoGenerationID) ([]*TypeInfoImpl,bool) {
    if t==nil||!t.ScopedTypeInfoReadyFor(generation,nil){return nil,false}
    source,ok:=t.requireScopedOwner().statsTaskProvenance.SourceDependencies()
    if !ok{return nil,false}
    direct:=make([]*TypeInfoImpl,0,source.Len())
    if !source.Each(func(entry scalachamp.MapEntry[frontend.AbstractImport,info.ExternalTypeInfo])bool{
        owner,ok:=entry.Value.(*TypeInfoImpl)
        if !ok||!owner.ScopedTypeInfoReadyFor(generation,nil){return false}
        direct=append(direct,owner)
        return true
    }){return nil,false}
    return direct,true
}

// scopedTransitiveOwnerSet is the actual TypeInfoImpl source value-set.
// A same-generation concrete Go owner is the retained source object identity:
// TypeInfoImpl is an ordinary Scala class with reference equality.
//
// The original TypeInfoImpl is an ordinary Scala class with no hashCode
// or equals override. Java Object identity hashes are stable in an
// execution, but their numeric values are not specified across executions.
// Reuse the existing one process-stable concrete receiver-owner hash,
// shared by source cache, proof/member products and owner Sets. Generation
// admission is separate from Object.hashCode. The CHAMP traversal is the
// source order relative to that witness, not a claim of a particular JVM
// execution's numeric identity hash or order.
func (t *TypeInfoImpl) ScopedSourceIdentityHash(generation *info.ScopedTypeInfoGenerationID) (uint32,bool) {
    if generation==nil||t==nil||t.scopedOwner==nil||t.scopedOwner.cacheGeneration!=generation{return 0,false}
    return scalaReceiverOwnerIdentityHash(t)
}

// One Ops instance belongs to this complete synchronous traversal,
// including all recursive flatMap inputs. Direct .values.toSet uses the
// generic source Set factory. A promoted HashSet keeps its actual factory.
// Every recursive dependency includes itself (the source default argument),
// independently of whether the outer owner is included.
func scopedTransitiveOwnerSet(t *TypeInfoImpl, generation *info.ScopedTypeInfoGenerationID, includeThis bool) (scalachamp.Set[*TypeInfoImpl],*scalachamp.Ops[*TypeInfoImpl],bool) {
    var zero scalachamp.Set[*TypeInfoImpl]
    if t==nil || generation==nil || !t.ScopedTypeInfoReadyFor(generation,nil) { return zero,nil,false }
    identity:=func(a,b *TypeInfoImpl)(bool,bool) {
        // Reference identity on actual same-generation concrete objects.
        // Do not force their hash during compact equality or admission.
        return a==b,a!=nil&&b!=nil&&a.scopedOwner!=nil&&b.scopedOwner!=nil&&
            a.scopedOwner.cacheGeneration==generation&&b.scopedOwner.cacheGeneration==generation
    }
    ops,known:=scalachamp.NewOps(func(owner *TypeInfoImpl)(uint32,bool){
        return owner.ScopedSourceIdentityHash(generation)
    },identity,identity)
    if !known { return zero,nil,false }
    active:=make(map[*TypeInfoImpl]bool)
    var visit func(*TypeInfoImpl,bool)(scalachamp.Set[*TypeInfoImpl],bool)
    visit=func(owner *TypeInfoImpl, includeOwner bool)(scalachamp.Set[*TypeInfoImpl],bool) {
        if active[owner] { return scalachamp.Set[*TypeInfoImpl]{},false }
        active[owner]=true
        defer delete(active,owner)
        direct,ok:=scopedStatsDirectOwners(owner,generation)
        if !ok { return scalachamp.Set[*TypeInfoImpl]{},false }
        builder,ok:=scalachamp.NewBuilder(ops,scalachamp.SetFactory)
        if !ok || !builder.AddValues(direct) { return scalachamp.Set[*TypeInfoImpl]{},false }
        deps,ok:=scalachamp.FlatMap(builder.Result(),ops,func(d *TypeInfoImpl)(scalachamp.Batch[*TypeInfoImpl],bool) {
            x,known:=visit(d,true)
            if !known{return scalachamp.Batch[*TypeInfoImpl]{},false}
            return scalachamp.FromSet(x),true
        })
        if !ok { return scalachamp.Set[*TypeInfoImpl]{},false }
        if includeOwner { return deps.Add(owner) }
        return deps,true
    }
    owners,known:=visit(t,includeThis)
    if !known { return zero,nil,false }
    return owners,ops,true
}

// StatsCollector.scala maps the includeThis=true Set to TypeInfo before
// its first tree search. Preserve that distinct consumer phase.
func scopedStatsTransitiveTypeInfos(t *TypeInfoImpl, generation *info.ScopedTypeInfoGenerationID) ([]*TypeInfoImpl,bool) {
    owners,ops,known:=scopedTransitiveOwnerSet(t,generation,true)
    if !known { return nil,false }
    // Source StatsCollector maps _.getTypeInfo before the first tree
    // predicate. Preserve all callback occurrences before any owner search.
    // Source Set.map uses its actual iterableFactory. The concrete method
    // returns this; preserve every iteration callback before the search,
    // including the promoted HashSet's builder and source order.
    mapped,known:=scalachamp.NewBuilder(ops,owners.Factory())
    if !known { return nil,false }
    if !owners.Each(func(owner *TypeInfoImpl)bool {
        concrete,ok:=owner.GetTypeInfo().(*TypeInfoImpl)
        return ok&&concrete==owner&&mapped.Add(concrete)
    }) { return nil,false }
    return mapped.Result().Elements()
}

// Desugar.scala uses getTransitiveTypeInfos(includeThis=false).toSeq. The
// raw ExternalTypeInfo order remains the actual source Set iterator order
// relative to the process-stable legal owner identity hash. The eventual
// real lowering calls getTypeInfo separately inside each imported package's
// sequential mapping body. Do not build includeThis=true then remove the
// root, which can change factory and iteration order. No scoped Desugar
// entry is activated.
type sourceDesugarImportedOwnerCell struct{head *TypeInfoImpl;tail *sourceDesugarImportedOwnerCell}
type SourceDesugarImportedOwnerList struct{head *sourceDesugarImportedOwnerCell;known bool}
func(v SourceDesugarImportedOwnerList)Each(f func(*TypeInfoImpl))bool{
    if !v.known||f==nil{return false}
    for c:=v.head;c!=nil;c=c.tail{f(c.head)}
    return true
}
func scopedDesugarImportedOwnerList(t *TypeInfoImpl,generation *info.ScopedTypeInfoGenerationID)(SourceDesugarImportedOwnerList,bool){
    owners,_,known:=scopedTransitiveOwnerSet(t,generation,false)
    if !known{return SourceDesugarImportedOwnerList{},false}
    // Actual Set.toSeq = immutable.Seq.from -> List.from, ordered
    // iterator; Nil or fresh cons cells, no getTypeInfo yet.
    var first,last *sourceDesugarImportedOwnerCell
    if !owners.Each(func(owner *TypeInfoImpl)bool{
        c:=&sourceDesugarImportedOwnerCell{head:owner}
        if first==nil{first=c}else{last.tail=c};last=c;return true
    }){return SourceDesugarImportedOwnerList{},false}
    return SourceDesugarImportedOwnerList{head:first,known:true},true
}
func scopedDesugarImportedOwners(t *TypeInfoImpl, generation *info.ScopedTypeInfoGenerationID) ([]*TypeInfoImpl,bool) {
    list,known:=scopedDesugarImportedOwnerList(t,generation)
    if !known{return nil,false}
    var out []*TypeInfoImpl
    if !list.Each(func(owner *TypeInfoImpl){out=append(out,owner)}){return nil,false}
    return out,true
}
