// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultDomainsContributor.analyze selected actual domain
// members, disabled dependency-analysis axiom path.
package silicon
import "gobra-direct/viper/silver"
type sourceUserDomainAnalyzeEffects struct{
    self *sourceUserDomainAnalyzeEffects
    prepare *sourceUserDomainPrepareEffects;functions *sourceBuiltinDomainFunctionEffects
    annotation *sourceDependencyEnableEffects;config func()(*Config,bool)
    dependency *sourceConfigDependencyWitness;noop *sourceNoopAnalysisWitness
    precondition *sourceFunctionPreconditionEffects;and *sourceAndVarargsEffects
    axiom *sourceAnalysisAxiomWitness
}
func(w *sourceUserDomainAnalyzeEffects)known(o *sourceUserDomainOwner)bool{
    return w!=nil&&w.self==w&&o!=nil&&w.prepare.known()&&w.functions.known()&&
        w.functions.factories==o.effects.keys.terms.factories&&w.annotation.known()&&w.config!=nil&&
        w.dependency!=nil&&w.noop.known()&&w.precondition.known()&&w.and.known()&&
        w.precondition.and==w.and.list&&w.and.list.authority==o.effects.keys&&
        w.axiom!=nil&&w.axiom.self==w.axiom&&w.axiom.companion!=nil&&w.axiom.caseClass!=nil
}
func sourceUserDomainCollectMembers(x *DefaultDomainsContributor,domain *silver.Domain,p *silver.Program,w *sourceUserDomainAnalyzeEffects)bool{
    if !sourceUserDomainKnown(x)||!silver.ScopedSourceBuiltinDomainKnown(domain)||!w.known(x.sourceUserDomain){return false}
    o:=x.sourceUserDomain
    if !sourceUserDomainCollectFunctions(x,domain,p,w.functions){return false}
    // Original independent domain-level annotation even when global
    // dependency analysis is disabled; module before domain.info.
    if !w.annotation.analyzerModule(){return false}
    domainEnabled,k:=sourceDependencyExtractEnableFromInfo(domain.Info(),w.annotation);if !k{return false}
    isEnabled:=true;if domainEnabled.IsDefined(){isEnabled=domainEnabled.Get()}
    return silver.ScopedSourceBuiltinDomainAxiomsEach(domain,func(ax silver.DomainAxiom)bool{
        translator:=o.translator
        toSort:=func(t silver.Type)(Sort,bool){return sourceSymbolConverterToSort(o.converter,t,o.effects.sortFactory)}
        // Original translateAxiom default builtin=false, then separate
        // FunctionPreconditionTransformer receiver prior actual args.
        term,k:=sourceDomainsTranslateAxiom(translator,ax,toSort,false);if !k{return false}
        precondition,k:=sourceFunctionPreconditionModule(w.precondition);if !k{return false}
        pres,k:=sourceFunctionPreconditionTransform(precondition,term,p,w.precondition);if !k{return false}
        config,k:=w.config();if !k||config==nil{return false}
        enabled,k:=sourceConfigDependencyEnabled(config,w.dependency);if !k{return false}
        if enabled{
            // Positive dependency analysis is not yet source-qualified.
            if !w.annotation.analyzerModule(){return false}
            axEnabled,k:=sourceDependencyExtractEnableFromInfo(ax.Info(),w.annotation);if !k{return false}
            enabled=isEnabled;if axEnabled.IsDefined(){enabled=axEnabled.Get()}
            if enabled{return false}
        }
        analysis,k:=sourceNoopAnalysisDefault(w.noop);if !k{return false}
        // Original repeated ax.exp; AddInfo actual selected no-op identity.
        info:=ax.Exp().Info();node:=ax.Exp()
        updated,k:=analysis.AddInfo(info,node).(*NoopAnalysisInfosT);if !k||updated!=analysis{return false}
        // Original collectedAxioms receiver before tuple argument,
        // And receiver before actual ref varargs, AxiomInfo receiver
        // before independent retained info/domainName.
        old:=o.axioms
        if !sourceSelectedFactoryModule(AndObj,o.effects.keys.terms.factories){return false}
        combined,k:=sourceAndApplyPair(AndObj,pres,term,w.and);if !k{return false}
        metadata,k:=sourceAnalysisAxiomInfoApply(w.axiom,func()(*NoopAnalysisInfosT,bool){return updated,true},func()(string,bool){return domain.Name(),true});if !k{return false}
        next,k:=old.incl(&sourceUserDomainAxiomPair{term:combined,info:metadata});if !k{return false}
        o.axioms=next;return true
    })
}
func sourceUserDomainAnalyze(x *DefaultDomainsContributor,p *silver.Program,w *sourceUserDomainAnalyzeEffects)bool{
    if !sourceUserDomainKnown(x)||!w.known(x.sourceUserDomain){return false}
    ready,k:=sourceUserDomainAnalyzePrepare(p,w.prepare);if !k||ready==nil||ready.self!=ready||ready.program!=p||ready.effects!=w.prepare{return false}
    if !sourceUserDomainCollectSorts(x,ready.types){return false}
    return ready.domains.Each(func(domain *silver.Domain)bool{return sourceUserDomainCollectMembers(x,domain,p,w)})
}
