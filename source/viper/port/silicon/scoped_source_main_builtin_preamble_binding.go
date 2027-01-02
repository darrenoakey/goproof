// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Bind actual four concrete builtin contributors into original
// preamble analyzer callbacks, preserve all other receiver paths.
package silicon
import "gobra-direct/viper/silver"
type sourceMainBuiltinPreambleBinding struct{
    self *sourceMainBuiltinPreambleBinding
    owner *sourceMainPreambleAnalysisEffects
    effects func(BuiltinDomainsContributor)(*sourceBuiltinCompleteAnalyzeEffects,bool)
    emission *sourceBuiltinPreambleEmitEffects
}
func sourceMainBuiltinContributor(v any)(BuiltinDomainsContributor,bool){
    switch t:=v.(type){
    case *DefaultSetsContributor:return t,true
    case *DefaultSequencesContributor:return t,true
    case *DefaultMultisetsContributor:return t,true
    case *DefaultMapsContributor:return t,true
    };return nil,false
}
func sourceMainBindBuiltinPreamble(v DefaultMainVerifier,w *sourceMainPreambleAnalysisEffects,b *sourceMainBuiltinPreambleBinding)bool{
    if w==nil||w.self!=w||w.verifier!=v||v==nil||w.wrappers==nil||!w.wrappers.known(v)||b==nil||b.self!=b||b.owner!=w||w.builtinBinding!=nil||b.effects==nil||!b.emission.known(v)||b.emission.wrappers!=w.wrappers||w.analyze==nil||w.declareSorts==nil||w.sortsAfterAnalysis==nil||w.declareSymbols==nil||w.emitAxioms==nil{return false}
    analyze,declareSorts,sortsAfterAnalysis,declareSymbols,emitAxioms:=w.analyze,w.declareSorts,w.sortsAfterAnalysis,w.declareSymbols,w.emitAxioms
    w.analyze=func(component any,p *silver.Program)bool{
        if x,k:=sourceMainBuiltinContributor(component);k{actual,k:=b.effects(x);return k&&actual.known(x)&&actual.functions.factories==b.emission.factories&&sourceBuiltinAnalyze(x,p,actual)}
        return analyze(component,p)
    }
    w.declareSorts=func(component any,sink ProverLike)bool{
        if x,k:=sourceMainBuiltinContributor(component);k{s,k:=sink.(AllProvers);return k&&sourceBuiltinDeclareSorts(x,s,b.emission)}
        return declareSorts(component,sink)
    }
    w.sortsAfterAnalysis=func(component any)(sourceMainSortIterable,bool){
        if x,k:=sourceMainBuiltinContributor(component);k{r,k:=sourceBuiltinSortsAfterAnalysis(x);return sourceMainSortIterable{builtin:r},k}
        return sortsAfterAnalysis(component)
    }
    w.declareSymbols=func(component any,sink ProverLike)bool{
        if x,k:=sourceMainBuiltinContributor(component);k{s,k:=sink.(AllProvers);return k&&sourceBuiltinDeclareSymbols(x,s,b.emission)}
        return declareSymbols(component,sink)
    }
    w.emitAxioms=func(component any,sink ProverLike)bool{
        if x,k:=sourceMainBuiltinContributor(component);k{s,k:=sink.(AllProvers);return k&&sourceBuiltinEmitAxioms(x,s,b.emission)}
        return emitAxioms(component,sink)
    }
    w.builtinBinding=b;return true
}
