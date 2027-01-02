// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original BuiltinDomainsContributor.analyze selected source
// ground types, load/instantiate and concrete transform callback.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
type sourceBuiltinInstancePair struct{typ *silver.DomainType;domain *silver.Domain}
func sourceBuiltinInstancePairKnown(p *sourceBuiltinInstancePair)bool{return p!=nil&&silver.ScopedSourceBuiltinTypeKnown(p.typ)&&silver.ScopedSourceBuiltinDomainKnown(p.domain)}
func sourceBuiltinInstancePairOps()(*scalachamp.Ops[*sourceBuiltinInstancePair],bool){
    return scalachamp.NewOps(func(p *sourceBuiltinInstancePair)(uint32,bool){
        if !sourceBuiltinInstancePairKnown(p){return 0,false}
        a,k:=silver.SourceTypeHash(p.typ);if !k{return 0,false}
        b,k:=silver.ScopedSourceBuiltinDomainHash(p.domain);if !k{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("Tuple2",a,b)
    },func(a,b *sourceBuiltinInstancePair)(bool,bool){
        if !sourceBuiltinInstancePairKnown(a)||!sourceBuiltinInstancePairKnown(b){return false,false}
        if a==b{return true,true}
        same,k:=silver.SourceTypeEqual(a.typ,b.typ);if !k||!same{return same,k}
        return silver.ScopedSourceBuiltinDomainEqual(a.domain,b.domain)
    },func(a,b *sourceBuiltinInstancePair)(bool,bool){return a==b,sourceBuiltinInstancePairKnown(a)&&sourceBuiltinInstancePairKnown(b)})
}
type sourceBuiltinAnalyzeEffects struct{
    self *sourceBuiltinAnalyzeEffects
    ground *silver.ScopedSourceGroundTypeAccess
    groundTypes *sourceBuiltinOrderedWitness[silver.GenericType]
    domainTypes *sourceBuiltinOrderedWitness[*silver.DomainType]
    instances *sourceBuiltinOrderedWitness[*sourceBuiltinInstancePair]
    url *sourceBuiltinURLWitness
    cache *sourceBuiltinProgramCacheWitness
    attachment func()(bool,bool)
    converter *sourceBuiltinAwareEffects
    // Actual QP-only nested ViperEmbedding companion and Snap module.
    embeddingCompanion func()bool
    embeddingSorts *sourceAtomicSortModuleWitness
}
func(w *sourceBuiltinAnalyzeEffects)known()bool{return w!=nil&&w.self==w&&w.ground.Known()&&w.groundTypes.known()&&w.domainTypes.known()&&w.instances.known()&&w.url.known()&&w.cache.known()&&w.attachment!=nil&&w.converter.known()}
type sourceBuiltinPrepared struct{
    self *sourceBuiltinPrepared
    contributor BuiltinDomainsContributor
    program *silver.Program
    effects *sourceBuiltinAnalyzeEffects
    empty bool
    types *sourceBuiltinOrderedSet[*silver.DomainType]
    instances *sourceBuiltinOrderedSet[*sourceBuiltinInstancePair]
}
func sourceBuiltinComputeGround(x BuiltinDomainsContributor,p *silver.Program,w *sourceBuiltinAnalyzeEffects)(*sourceBuiltinOrderedSet[silver.GenericType],bool){
    if !sourceBuiltinConcreteKnown(x)||!w.known(){return nil,false}
    o,_,_,_:=sourceBuiltinConcreteFields(x)
    if o.kind=="Set"{return sourceBuiltinComputeSetGround(x,p,w)}
    return sourceBuiltinGroundCollect(w.groundTypes,func()(scalachamp.Set[silver.Type],bool){return w.ground.GroundTypeInstances(p)},func(t silver.Type)(silver.GenericType,bool,bool){return o.tag(t)})
}
func sourceBuiltinAnalyzePrepare(x BuiltinDomainsContributor,p *silver.Program,w *sourceBuiltinAnalyzeEffects)(*sourceBuiltinPrepared,bool){
    if !sourceBuiltinConcreteKnown(x)||!w.known(){return nil,false}
    if _,k:=silver.ScopedSourceProgramFieldsOf(p);!k{return nil,false}
    ground,k:=sourceBuiltinComputeGround(x,p,w);if !k{return nil,false}
    out:=&sourceBuiltinPrepared{contributor:x,program:p,effects:w};out.self=out
    // Original early return before any sourceUrl/file loading.
    if ground.elements.size==0{out.empty=true;return out,true}
    url,k:=sourceBuiltinSourceURL(x,w.url);if !k{return nil,false}
    // Original private loadProgramFromUrl calls actual companion
    // receiver before Verifier.config dependency-analysis getter.
    cache,k:=sourceBuiltinProgramCacheModule(w.cache);if !k{return nil,false}
    attach,k:=w.attachment();if !k{return nil,false}
    sourceProgram,k:=sourceBuiltinLoadCachedProgram(cache,url.value,attach);if !k{return nil,false}
    o,_,_,_:=sourceBuiltinConcreteFields(x)
    domain,k:=silver.ScopedSourceBuiltinFindDomain(sourceProgram,o.name);if !k{return nil,false}
    // All four selected source transformSourceDomain inherit identity.
    if !silver.ScopedSourceBuiltinDomainKnown(domain){return nil,false}
    types,k:=sourceBuiltinOrderedMap(ground,w.domainTypes,func(t silver.GenericType)(*silver.DomainType,bool){return silver.ScopedSourceBuiltinDomainType(domain,t)});if !k{return nil,false}
    // Original instantiateWithDomain maps actual insertion-ordered
    // set: independent no-filter member substitution/Domain.copy,
    // actual concrete transform then fresh pair.
    instances,k:=sourceBuiltinOrderedMap(types,w.instances,func(t *silver.DomainType)(*sourceBuiltinInstancePair,bool){
        instance,k:=silver.ScopedSourceBuiltinDomainInstantiate(sourceProgram,domain,t);if !k{return nil,false}
        if o.kind=="Seq"{instance,k=silver.ScopedSourceBuiltinSequenceDomainTransform(instance,t);if !k{return nil,false}}
        pair:=&sourceBuiltinInstancePair{typ:t,domain:instance};return pair,sourceBuiltinInstancePairKnown(pair)
    });if !k{return nil,false}
    out.types,out.instances=types,instances;return out,true
}
