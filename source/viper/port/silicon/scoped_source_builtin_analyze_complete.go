// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected BuiltinDomainsContributor.analyze full choreography.
package silicon
import "gobra-direct/viper/silver"
type sourceBuiltinCompleteAnalyzeEffects struct{
    self *sourceBuiltinCompleteAnalyzeEffects
    keys *sourceBuiltinKeyAuthority
    prepare *sourceBuiltinAnalyzeEffects
    functions *sourceBuiltinDomainFunctionEffects
    transform *sourceBuiltinAxiomTransformEffects
}
func(w *sourceBuiltinCompleteAnalyzeEffects)known(v BuiltinDomainsContributor)bool{
    return w!=nil&&w.self==w&&w.keys.matches(v,w.prepare)&&w.functions.known()&&w.transform.known()&&w.functions.factories==w.keys.terms.factories&&w.transform.apps.factories==w.keys.terms.factories
}
func sourceBuiltinAnalyze(x BuiltinDomainsContributor,p *silver.Program,w *sourceBuiltinCompleteAnalyzeEffects)bool{
    if !w.known(x){return false}
    prepared,k:=sourceBuiltinAnalyzePrepare(x,p,w.prepare);if !k||prepared==nil||prepared.self!=prepared||prepared.contributor!=x||prepared.program!=p||prepared.effects!=w.prepare{return false}
    if prepared.empty{return true}
    // Original independent actual collection regions, no later
    // region if a selected source qualification is unavailable.
    if !sourceBuiltinCollectSorts(x,prepared.types,w.prepare.converter){return false}
    if !sourceBuiltinCollectFunctions(x,prepared.instances,p,w.prepare.converter,w.functions){return false}
    return sourceBuiltinCollectAxioms(x,prepared.instances,w.prepare.converter,w.transform)
}
func sourceBuiltinSortsAfterAnalysis(x BuiltinDomainsContributor)(*sourceBuiltinOrderedSet[Sort],bool){
    if !sourceBuiltinConcreteKnown(x){return nil,false};o:=sourceBuiltinDomainBase(x).sourceBuiltin;return o.sorts,o.sorts.known()
}
func sourceBuiltinSymbolsAfterAnalysis(x BuiltinDomainsContributor)(*sourceBuiltinOrderedSet[*DomainFun],bool){
    if !sourceBuiltinConcreteKnown(x){return nil,false};o:=sourceBuiltinDomainBase(x).sourceBuiltin;return o.functions,o.functions.known()
}
func sourceBuiltinAxiomsAfterAnalysis(x BuiltinDomainsContributor)(*sourceBuiltinOrderedSet[Term],bool){
    if !sourceBuiltinConcreteKnown(x){return nil,false};o:=sourceBuiltinDomainBase(x).sourceBuiltin;return o.axioms,o.axioms.known()
}
