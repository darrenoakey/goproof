// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainsContributor declarations and inherited
// AllProvers.assumeAxioms selected false debug path.
package silicon
type sourceBuiltinPreambleEmitEffects struct{
    self *sourceBuiltinPreambleEmitEffects
    wrappers *sourceSortWrapperEmitEffects
    factories *sourceSelectedFactoryWitness
    debugMode func(*DefaultAllProversT)(bool,bool)
    assume func(ProverLike,Term)bool
}
func(w *sourceBuiltinPreambleEmitEffects)known(v DefaultMainVerifier)bool{return w!=nil&&w.self==w&&w.wrappers.known(v)&&w.factories.known()&&w.debugMode!=nil&&w.assume!=nil}
func sourceBuiltinDeclareSorts(x BuiltinDomainsContributor,sink AllProvers,w *sourceBuiltinPreambleEmitEffects)bool{
    p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(p.mainVerifier){return false}
    sorts,k:=sourceBuiltinSortsAfterAnalysis(x);if !k{return false}
    return sorts.foreach(func(s Sort)bool{
        if !sourceSelectedFactoryModule(SortDeclObj,w.factories){return false}
        decl,k:=sourceSortDeclApply(SortDeclObj,s,w.factories);return k&&sourceAllProversDeclare(sink,decl,w.wrappers)
    })
}
func sourceBuiltinDeclareSymbols(x BuiltinDomainsContributor,sink AllProvers,w *sourceBuiltinPreambleEmitEffects)bool{
    p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(p.mainVerifier){return false}
    functions,k:=sourceBuiltinSymbolsAfterAnalysis(x);if !k{return false}
    return functions.foreach(func(f *DomainFun)bool{
        if !sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return false}
        decl,k:=sourceFunctionDeclApply(FunctionDeclObj,f,w.factories);return k&&sourceAllProversDeclare(sink,decl,w.wrappers)
    })
}
func sourceBuiltinAllProversAssume(sink *DefaultAllProversT,t Term,w *sourceBuiltinPreambleEmitEffects)bool{
    if sink==nil||sink.Self()!=sink||!w.known(sink.mainVerifier)||!sourceBuiltinAxiomTermKeyKnown(t){return false}
    c:=w.wrappers.preamble.comments
    // Original independently decider.prover.assume then pooledVerifiers.assume.
    d,k:=c.decider(sink.mainVerifier);if !k||d==nil{return false};prover,k:=c.prover(d);if !k||prover==nil||!w.assume(prover,t){return false}
    manager,k:=c.poolManager(sink.mainVerifier);if !k||manager==nil{return false};pooled,k:=c.pooled(manager);return k&&pooled!=nil&&w.assume(pooled,t)
}
func sourceBuiltinEmitAxioms(x BuiltinDomainsContributor,sink AllProvers,w *sourceBuiltinPreambleEmitEffects)bool{
    p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(p.mainVerifier){return false}
    axioms,k:=sourceBuiltinAxiomsAfterAnalysis(x);if !k{return false}
    // Original sink.assumeAxioms(collectedAxioms,literal) inherited
    // ProverLike.debugMode check, selected false then terms.foreach.
    debug,k:=w.debugMode(p);if !k||debug{return false}
    return axioms.foreach(func(t Term)bool{return sourceBuiltinAllProversAssume(p,t,w)})
}
