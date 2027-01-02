// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultDomainsContributor declarations / axiom emission.
package silicon
type sourceUserDomainEmitEffects struct{
    self *sourceUserDomainEmitEffects
    emitter *sourceBuiltinPreambleEmitEffects
    terms *sourceBuiltinOrderedWitness[Term]
}
func(w *sourceUserDomainEmitEffects)known(x *DefaultDomainsContributor,v DefaultMainVerifier)bool{
    return w!=nil&&w.self==w&&sourceUserDomainKnown(x)&&w.emitter.known(v)&&
        w.emitter.factories==x.sourceUserDomain.effects.keys.terms.factories&&w.terms.known()&&
        w.terms.keys==x.sourceUserDomain.effects.keys.axioms
}
func sourceUserDomainDeclareSorts(x *DefaultDomainsContributor,sink AllProvers,w *sourceUserDomainEmitEffects)bool{
    p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(x,p.mainVerifier){return false}
    return x.sourceUserDomain.sorts.foreach(func(s Sort)bool{
        if !sourceSelectedFactoryModule(SortDeclObj,w.emitter.factories){return false}
        decl,k:=sourceSortDeclApply(SortDeclObj,s,w.emitter.factories);return k&&sourceAllProversDeclare(sink,decl,w.emitter.wrappers)
    })
}
func sourceUserDomainDeclareSymbols(x *DefaultDomainsContributor,sink AllProvers,w *sourceUserDomainEmitEffects)bool{
    p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(x,p.mainVerifier){return false}
    return x.sourceUserDomain.functions.foreach(func(f *DomainFun)bool{
        if !sourceSelectedFactoryModule(FunctionDeclObj,w.emitter.factories){return false}
        decl,k:=sourceFunctionDeclApply(FunctionDeclObj,f,w.emitter.factories);return k&&sourceAllProversDeclare(sink,decl,w.emitter.wrappers)
    })
}
func sourceUserDomainAxiomsAfterAnalysis(x *DefaultDomainsContributor,w *sourceUserDomainEmitEffects)(*sourceBuiltinOrderedSet[Term],bool){
    if !sourceUserDomainKnown(x)||w==nil||w.self!=w||!w.terms.known()||w.terms.keys!=x.sourceUserDomain.effects.keys.axioms{return nil,false}
    return sourceBuiltinOrderedMap(x.sourceUserDomain.axioms,w.terms,func(p *sourceUserDomainAxiomPair)(Term,bool){if !sourceUserDomainAxiomPairKnown(p){return nil,false};return p.term,true})
}
func sourceUserDomainEmitAxioms(x *DefaultDomainsContributor,sink AllProvers,w *sourceUserDomainEmitEffects)bool{
    p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(x,p.mainVerifier){return false}
    // Original AllProvers inherits ProverLike.assumeAxiomsWithAnalysisInfo:
    // actual strict ordered axiom tuple map before independent assumeAxioms.
    axioms,k:=sourceUserDomainAxiomsAfterAnalysis(x,w);if !k{return false}
    debug,k:=w.emitter.debugMode(p);if !k||debug{return false}
    return axioms.foreach(func(t Term)bool{return sourceBuiltinAllProversAssume(p,t,w.emitter)})
}
