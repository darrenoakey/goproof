// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Selected actual DefaultFunctionsSupporter receiver in original
// DefaultMainVerifier.analyzeProgramAndEmitPreambleContributions.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMainFunctionsPreambleBinding struct{
    self *sourceMainFunctionsPreambleBinding
    effects *sourceMainPreambleAnalysisEffects
    analyze *sourceFunctionsSupporterAnalyzeEffects
    symbols *sourceFunctionsSupporterSymbolEffects
}
func sourceMainBindFunctionsPreamble(v DefaultMainVerifier,w *sourceMainPreambleAnalysisEffects,b *sourceMainFunctionsPreambleBinding)bool{
    if w==nil||w.self!=w||w.verifier!=v||v==nil||w.concreteBinding==nil||w.functionsBinding!=nil||!w.wrappers.known(v)||b==nil||b.self!=b||b.effects!=w||!b.analyze.known()||!b.symbols.known(){return false}
    if w.analyze==nil||w.declareSorts==nil||w.sortsAfterAnalysis==nil||w.declareSymbols==nil||w.emitAxioms==nil||w.functionsSupporter==nil{return false}
    // Same actual concrete supporter retained by its verifier; other
    // contributors continue to use the already-qualified callbacks.
    owned:=func(c *DefaultFunctionsSupporterT)bool{return sourceFunctionsSupporterKnown(c)&&c.verifier==v}
    analyze:=w.analyze;declareSorts:=w.declareSorts;sorts:=w.sortsAfterAnalysis;declareSymbols:=w.declareSymbols;emitAxioms:=w.emitAxioms
    w.analyze=func(component any,p *silver.Program)bool{
        if c,k:=component.(*DefaultFunctionsSupporterT);k{return owned(c)&&sourceFunctionsSupporterAnalyze(c,p,b.analyze)}
        return analyze(component,p)
    }
    w.declareSorts=func(component any,sink ProverLike)bool{
        if c,k:=component.(*DefaultFunctionsSupporterT);k{return owned(c)} // original no-op
        return declareSorts(component,sink)
    }
    w.sortsAfterAnalysis=func(component any)(sourceMainSortIterable,bool){
        if c,k:=component.(*DefaultFunctionsSupporterT);k{
            if !owned(c){return sourceMainSortIterable{},false}
            return sourceMainSortIterable{list:c.sourceFunctionsSupporter.sortsAfterAnalysis},true
        }
        return sorts(component)
    }
    w.declareSymbols=func(component any,sink ProverLike)bool{
        if c,k:=component.(*DefaultFunctionsSupporterT);k{s,k:=sink.(AllProvers);return k&&owned(c)&&sourceFunctionsSupporterDeclareSymbols(c,s,b.symbols,w.wrappers)}
        return declareSymbols(component,sink)
    }
    w.emitAxioms=func(component any,sink ProverLike)bool{
        if c,k:=component.(*DefaultFunctionsSupporterT);k{return owned(c)} // original no-op
        return emitAxioms(component,sink)
    }
    // Original independent functionsSupporter getter demands remain in
    // the actual analyzer. Only selected getter/setter implementations
    // now retain the same source Map cells.
    w.functionData=func(receiver FunctionsSupporter)(scala21318treeseqmap.SourceValueTreeSeqMap,bool){
        c,k:=receiver.(*DefaultFunctionsSupporterT);if !k||!owned(c){return scala21318treeseqmap.SourceValueTreeSeqMap{},false}
        return c.sourceFunctionsSupporter.functionData,true
    }
    w.setPredicateData=func(receiver FunctionsSupporter,pd scala21318treeseqmap.SourceValueTreeSeqMap)bool{
        c,k:=receiver.(*DefaultFunctionsSupporterT);if !k||!owned(c)||!pd.Known(){return false}
        o:=c.sourceFunctionsSupporter;o.predicateData=pd;o.predicateAssigned=true
        return sourceFunctionsSupporterKnown(c)
    }
    w.functionsBinding=b;return true
}
