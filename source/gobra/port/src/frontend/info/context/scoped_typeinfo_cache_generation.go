// Private scoped constructor/cache namespace. Existing CheckSources is unchanged.
package context

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

type scopedTypeInfoFactory func(*info.ScopedTypeInfoGenerationID,info.GoTree,map[frontend.AbstractImport]info.ExternalTypeInfo,bool,frontend.Config,*info.ScopedRewrittenTaskProvenance) info.TypeInfoImpl

// One pointer per selected, complete constructor assembly. Never per request,
// AST, or cache miss. The non-zero-sized function field preserves pointer
// identity and retains that generation's actual allocation-only factory.
type scopedTypeInfoGeneration struct {
    factory scopedTypeInfoFactory
    id *info.ScopedTypeInfoGenerationID
    keyDomain *scopedTypeInfoSourceCacheKeyDomain
}

func newScopedTypeInfoGeneration(factory scopedTypeInfoFactory) *scopedTypeInfoGeneration {
    if factory==nil { util.Violation("scoped TypeInfo cache requires its complete constructor") }
    id,ok:=info.NewScopedTypeInfoGenerationID()
    if !ok { util.Violation("scoped TypeInfo cache requires its member name domain") }
    return &scopedTypeInfoGeneration{factory:factory,id:id,keyDomain:newScopedTypeInfoSourceCacheKeyDomain(id)}
}

type scopedTypeInfoCacheKey struct {
    generation *scopedTypeInfoGeneration
    sourceKey string
}

type scopedTypeInfoConstructionCheck interface {
    ScopedTypeInfoReadyFor(*info.ScopedTypeInfoGenerationID,info.GoTree) bool
    ScopedTypeInfoTaskProvenanceFor(*info.ScopedRewrittenTaskProvenance) bool
}

// Adopt only inside actual CheckSources once a single complete generation
// has been selected. No TypeCheck request or evaluation is part of a cache
// entry. The caller still joins dependencies and handles Errors separately.
func (g *scopedTypeInfoGeneration) getTypeInfo(pkg *ast.PPackage, source info.ScopedSourceDependencies,
    main bool,config frontend.Config,provenance *info.ScopedTypeCheckTaskProvenance,
) (t info.TypeInfoImpl,hit bool) {
    if g==nil || g.factory==nil || g.id==nil || g.keyDomain==nil { util.Violation("missing scoped TypeInfo cache generation") }
    if !provenance.MatchesOriginalPackage(pkg)||!source.Valid() {
        util.Violation("scoped TypeInfo requires exact task package and dependency provenance")
    }
    // Source Map is the actual successful toMap result, retained through
    // the constructor. Project native lookup and ordered cache fold keys
    // exactly once from its own traversal, with no second map construction.
    deps:=make(map[frontend.AbstractImport]info.ExternalTypeInfo,source.Len())
    order:=make([]frontend.AbstractImport,0,source.Len())
    if !source.Each(func(entry scalachamp.MapEntry[frontend.AbstractImport,info.ExternalTypeInfo]) bool {
        if !scopedAdmittedDependencyKey(entry.Key){return false}
        if _,present:=deps[entry.Key];present{return false}
        owner,ok:=entry.Value.(*implementation.TypeInfoImpl)
        if !ok||!owner.ScopedTypeInfoReadyFor(g.id,nil){return false}
        deps[entry.Key]=owner
        order=append(order,entry.Key)
        return true
    }) || !provenance.MatchesDependencyKeys(deps) {
        util.Violation("scoped TypeInfo requires its complete source Map of same-generation published dependencies")
    }
    construct:=func() info.TypeInfoImpl {
        rewritten:=rewritePredConstructors(pkg,deps)
        // Bind only this actual newly rewritten pointer, exactly once on
        // the construction path. The original task witness remains immutable.
        ownerProvenance,known:=provenance.BindRewrittenPackage(rewritten,source)
        if !known { util.Violation("scoped TypeInfo construction lost its actual task rewrite provenance") }
        tree:=info.NewGoTree(rewritten)
        candidate:=g.factory(g.id,tree,deps,main,config,ownerProvenance)
        check,ok:=candidate.(scopedTypeInfoConstructionCheck)
        if !ok || !check.ScopedTypeInfoReadyFor(g.id,tree) || !check.ScopedTypeInfoTaskProvenanceFor(ownerProvenance) {
            util.Violation("scoped TypeInfo factory did not return its own fully bound tree owner")
        }
        return candidate
    }
    if !config.CacheParserAndTypeChecker { return construct(),false }
    // The source only hashes before lookup when caching is enabled.
    // Preserve the original hash-based key, including its collisions,
    // not the inherited ordinary reflective AST serialization.
    sourceKey,known:=g.keyDomain.getCacheKey(pkg,deps,order,main,config)
    if !known {util.Violation("scoped TypeInfo source cache key is unavailable")}
    // A struct key cannot be the legacy key's string dynamic type.
    // FlushCache clears both.
    key:=scopedTypeInfoCacheKey{generation:g,sourceKey:sourceKey}
    v,_:=typeInfoCache.LoadOrStore(key,&typeInfoCacheEntry{})
    entry:=v.(*typeInfoCacheEntry)
    entry.mu.Lock()
    defer entry.mu.Unlock()
    // The source cache returns the existing TypeInfo object with its original
    // immutable task provenance. Never replace it with the new caller's.
    if entry.info!=nil { return entry.info,true }
    // After a panic nil remains; the empty slot can be retried by another
    // caller. Assign concrete owner only after all construction guards pass.
    next:=construct()
    entry.info=next
    return next,false
}
