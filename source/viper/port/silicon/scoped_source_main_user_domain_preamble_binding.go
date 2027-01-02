// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected user-domain contributor dispatch into original main preamble.
package silicon
import "gobra-direct/viper/silver"
type sourceMainUserDomainPreambleBinding struct{
    self *sourceMainUserDomainPreambleBinding;owner *sourceMainPreambleAnalysisEffects
    actual *DefaultDomainsContributor;analysis *sourceUserDomainAnalyzeEffects;emission *sourceUserDomainEmitEffects
}
func sourceMainBindUserDomainPreamble(v DefaultMainVerifier,w *sourceMainPreambleAnalysisEffects,b *sourceMainUserDomainPreambleBinding)bool{
    if !w.known(v)||b==nil||b.self!=b||b.owner!=w||w.userBinding!=nil||!sourceUserDomainKnown(b.actual)||!b.analysis.known(b.actual.sourceUserDomain)||!b.emission.known(b.actual,v)||b.emission.emitter.wrappers!=w.wrappers{return false}
    analyze,declareSorts,sortsAfterAnalysis,declareSymbols,emitAxioms:=w.analyze,w.declareSorts,w.sortsAfterAnalysis,w.declareSymbols,w.emitAxioms
    w.analyze=func(component any,p *silver.Program)bool{
        if x,k:=component.(*DefaultDomainsContributor);k{return x==b.actual&&sourceUserDomainAnalyze(x,p,b.analysis)}
        return analyze(component,p)
    }
    w.declareSorts=func(component any,sink ProverLike)bool{
        if x,k:=component.(*DefaultDomainsContributor);k{s,k:=sink.(AllProvers);return k&&x==b.actual&&sourceUserDomainDeclareSorts(x,s,b.emission)}
        return declareSorts(component,sink)
    }
    w.sortsAfterAnalysis=func(component any)(sourceMainSortIterable,bool){
        if x,k:=component.(*DefaultDomainsContributor);k{if x!=b.actual||!sourceUserDomainKnown(x){return sourceMainSortIterable{},false};return sourceMainSortIterable{builtin:x.sourceUserDomain.sorts},true}
        return sortsAfterAnalysis(component)
    }
    w.declareSymbols=func(component any,sink ProverLike)bool{
        if x,k:=component.(*DefaultDomainsContributor);k{s,k:=sink.(AllProvers);return k&&x==b.actual&&sourceUserDomainDeclareSymbols(x,s,b.emission)}
        return declareSymbols(component,sink)
    }
    w.emitAxioms=func(component any,sink ProverLike)bool{
        if x,k:=component.(*DefaultDomainsContributor);k{s,k:=sink.(AllProvers);return k&&x==b.actual&&sourceUserDomainEmitAxioms(x,s,b.emission)}
        return emitAxioms(component,sink)
    }
    w.emitUniqueness=func(x *DefaultDomainsContributor,sink ProverLike)bool{
        s,k:=sink.(AllProvers);return k&&x==b.actual&&sourceUserDomainEmitUniqueness(x,s,b.emission,b.analysis.and.list.bools)
    }
    w.userBinding=b;return true
}
