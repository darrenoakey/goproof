// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Desugar.scala:3206–3210,3359–3399 and 457–459.
// Private dormant source type registration; never mirror mutations
// into ordinary string/native-map representations.
package desugar

import (
    in "gobra-direct/ast/ast_internal"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/theory"
    "gobra-direct/viper/rt"
    "unicode/utf8"
)

type scopedTypeRegistrationState struct{
    types scalachamp.Set[in.Type]
    definedTypes scopedDefinedTypeMap
    definedTypesSet scalachamp.Set[*scopedDefinedTypeKey]
}

func newScopedTypeRegistrationState()*scopedTypeRegistrationState{
    fail:=func(){panic(scopedLoweringAttributionUnavailable{stage:"source type registration allocation"})}
    types,ok:=scalachamp.NewOps(in.ScopedSourceInternalTypeHash,in.ScopedSourceInternalTypeEqual,in.ScopedSourceInternalTypeSame)
    if !ok{fail()}
    ts,ok:=scalachamp.Empty(types,scalachamp.SetFactory)
    if !ok{fail()}
    keys:=in.SourceDefinedTypeKeyOps()
    maps:=in.SourceDefinedTypeMapOps()
    dt,ok:=scalachamp.EmptyMap(maps,scalachamp.SmallMapFactory)
    if !ok{fail()}
    ds,ok:=scalachamp.Empty(keys,scalachamp.SetFactory)
    if !ok{fail()}
    return &scopedTypeRegistrationState{ts,dt,ds}
}
func (d *desugarer) requireScopedTypeRegistration()*scopedTypeRegistrationState{
    if d==nil||d.scopedAttribution==nil||d.scopedTypeRegistration==nil{
        panic(scopedLoweringAttributionUnavailable{stage:"source type registration state"})
    }
    return d.scopedTypeRegistration
}

// registerType: source immutable Set.incl then return the originally
// supplied t, not the retained representative of an equal element.
func (d *desugarer) registerScopedTopType(t in.Type){
    r:=d.requireScopedTypeRegistration()
    if _,ok:=t.(in.TopType);!ok{panic(scopedLoweringAttributionUnavailable{stage:"source TopType carrier"})}
    updated,ok:=r.types.Add(t)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source TopType Set.incl"})}
    r.types=updated
}

// Source constructor Tuple2 occurs separately for contains, mark and
// map update. The mark is published before recursively lowering the
// declaration RHS. Re-read the current immutable maps on update after
// recursive typeD; never overwrite their recursive additions.
func (d *desugarer) registerScopedDefinedType(t *st.DeclaredT,addr theory.Addressability,src sourceMeta)*in.DefinedT{
    name:=d.nm.declaredType(t)
    r:=d.requireScopedTypeRegistration()
    register:=func(mod theory.Addressability){
        exists,known:=r.definedTypesSet.Contains(&scopedDefinedTypeKey{Name:name,Addressability:mod})
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"source definedTypesSet.contains"})}
        if exists{return}
        marked,ok:=r.definedTypesSet.Add(&scopedDefinedTypeKey{Name:name,Addressability:mod})
        if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source definedTypesSet.incl"})}
        r.definedTypesSet=marked
        ctx:=contextInfo(t.Context())
        var rhs ast.PType
        switch decl:=t.Decl().(type){
        case *ast.PTypeDef:rhs=decl.Right
        case *ast.PTypeAlias:rhs=decl.Right
        default:panic(scopedLoweringAttributionUnavailable{stage:"source declared type right"})
        }
        entry:=d.typeD(d.loweringSymbType(ctx,rhs),theory.Underlying(mod),src)
        mapped,ok:=r.definedTypes.Updated(&scopedDefinedTypeKey{Name:name,Addressability:mod},entry)
        if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source definedTypes.updated"})}
        r.definedTypes=mapped
    }
    inverted:=!addr
    register(addr)
    register(inverted)
    return in.NewDefinedT(name,addr)
}

// Source underlyingType's Map.apply. Missing known key is the source
// NoSuchElementException; unknown native equality is not missing.
func (d *desugarer) scopedDefinedType(t *in.DefinedT)in.Type{
    r:=d.requireScopedTypeRegistration()
    value,found,known:=r.definedTypes.Get(&scopedDefinedTypeKey{Name:t.Name,Addressability:t.GetAddressability()})
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"source definedTypes.apply"})}
    if !found{
        // Source Map0 can report absence without hashing/comparing.
        // Its subsequent diagnostic still needs the decoded String.
        if !utf8.ValidString(t.Name){panic(scopedLoweringAttributionUnavailable{stage:"source definedTypes.apply missing diagnostic name"})}
        panic(rt.NewNoSuchElementException("key not found: ("+t.Name+","+t.GetAddressability().String()+")"))
    }
    return value
}

// Source types.toVector retains the actual Set iterator order.
func (d *desugarer) sourceScopedTypesVector()in.SourceDesugarResultVector[in.TopType]{
    r:=d.requireScopedTypeRegistration()
    out:=make([]in.TopType,0,r.types.Len())
    if !r.types.Each(func(t in.Type)bool{
        top,ok:=t.(in.TopType);if !ok{return false}
        out=append(out,top);return true
    }){panic(scopedLoweringAttributionUnavailable{stage:"source TopType Set.toVector"})}
    return in.NewSourceDesugarResultVectorFromMappedResult(out)
}
func(d *desugarer)scopedTypesVector()[]in.TopType{
    return d.sourceScopedTypesVector().Values()
}
