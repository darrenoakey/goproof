// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultDomainsContributor uniqueness assumptions.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceUserDomainUniqueValues struct{mapOwner *sourceUserDomainUniqueMap}
func sourceUserDomainUniquenessAfterAnalysis(x *DefaultDomainsContributor,w *sourceUserDomainEmitEffects,bools *sourceBooleanLiteralWitness)(sourcewriterlist.List[Term],bool){
    if !sourceUserDomainKnown(x)||w==nil||w.self!=w||!bools.known(){return sourcewriterlist.List[Term]{},false};o:=x.sourceUserDomain
    // Original uniqueSymbols.map.values fresh value Iterable before
    // Distinct companion passed as Function1.
    values:=&sourceUserDomainUniqueValues{mapOwner:o.unique}
    if !sourceUserDomainUniqueMapKnown(values.mapOwner,o.effects.unique)||!sourceSelectedFactoryModule(DistinctObj,o.effects.keys.terms.factories){return sourcewriterlist.List[Term]{},false}
    // Original Map.values Iterable.map via View.Map, List.from
    // knownSize0 skips iterator and callback; positive complete List.
    if values.mapOwner.value.Len()==0{return sourcewriterlist.Nil[Term](),true}
    it,k:=scalachamp.NewSourceMapValueIterator(values.mapOwner.value);if !k{return sourcewriterlist.List[Term]{},false}
    return sourcewriterlist.FromIteratorQualified(func()(Term,bool,bool){
        more,k:=it.HasNext();if !k||!more{return nil,false,k};value,k:=it.Next();if !k{return nil,false,false}
        term,k:=sourceDistinctApply(DistinctObj,value,o.effects.keys,bools);return term,k,k
    })
}
func sourceUserDomainEmitUniqueness(x *DefaultDomainsContributor,sink AllProvers,w *sourceUserDomainEmitEffects,bools *sourceBooleanLiteralWitness)bool{
    p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(x,p.mainVerifier)||!bools.known(){return false}
    // Original sink.assumeAxioms receiver already supplied; actual
    // InsertionOrderedSet companion before inner uniqueness getter.
    if !w.terms.module(){return false}
    terms,k:=sourceUserDomainUniquenessAfterAnalysis(x,w,bools);if !k{return false}
    // Original apply(Iterable) from nonset: newBuilder before actual
    // List iterator, append complete before result.
    b,k:=sourceBuiltinOrderedNewBuilder(w.terms);if !k{return false}
    it,k:=sourcewriterlist.NewSourceListIterator(terms);if !k{return false}
    for{more,k:=it.HasNext();if !k{return false};if !more{break};term,k:=it.Next();if !k||!b.add(term){return false}}
    ordered,k:=b.result();if !k{return false}
    debug,k:=w.emitter.debugMode(p);if !k||debug{return false}
    return ordered.foreach(func(t Term)bool{return sourceBuiltinAllProversAssume(p,t,w.emitter)})
}
