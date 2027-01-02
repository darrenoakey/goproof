// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")

type sourceFunctionDataConstructorEffects struct{
    self *sourceFunctionDataConstructorEffects
    class func()bool
    prefix *sourceFunctionDataPrefixEffects
    config *sourceConfigDependencyWitness
    analysis *sourceNoopAnalysisWitness
    applications *sourceAppFactoryEffects
    metadata *sourceFunctionDataAxiomMetadataEffects
    axioms *sourceFunctionDataAxiomTailEffects
}
type sourceFunctionDataConstruction struct{
    self *sourceFunctionDataConstruction
    effects *sourceFunctionDataConstructorEffects
    used bool
    result *FunctionData
}
func(w *sourceFunctionDataConstructorEffects)known()bool{
    return w!=nil&&w.self==w&&w.class!=nil&&w.prefix.known()&&w.config!=nil&&w.analysis.known()&&w.applications.known()&&w.applications.factories==w.prefix.versions.factories&&w.metadata.known()&&w.axioms!=nil&&w.axioms.self==w.axioms
}
// The actual new-expression class demand occurs before the caller's
// constructor argument evaluations. This is only a technical continuation
// token, not a published FunctionData result or a second source object.
func sourceFunctionDataClass(w *sourceFunctionDataConstructorEffects)(*sourceFunctionDataConstruction,bool){
    if !w.known()||!w.class(){return nil,false}
    c:=&sourceFunctionDataConstruction{effects:w};c.self=c;return c,true
}
func sourceFunctionDataConstruct(c *sourceFunctionDataConstruction,programFunction *silver.Function,height int32,quantifiedFields any,program *silver.Program,translator *HeapAccessReplacingExpressionTranslator,predicateData func(*silver.Predicate)(*PredicateData,bool),config *Config,reporter silver.Reporter)(*FunctionData,bool){
    if c==nil||c.self!=c||c.used||!c.effects.known(){return nil,false};c.used=true;w:=c.effects
    // Original inherited fields and first class-body values through the
    // final eager fields. Any witnessed failure is technical, and no
    // partially constructed owner can escape this source new-expression.
    o,k:=sourceNewFunctionDataPrefix(programFunction,height,quantifiedFields,program,translator,predicateData,config,reporter,w.prefix);if !k{return nil,false}
    if _,k=sourceFunctionDataBuildArguments(o);!k{return nil,false}
    if _,k=sourceFunctionDataBuildAnalysis(o,w.config,w.analysis);!k{return nil,false}
    if _,k=sourceFunctionDataBuildApplications(o,w.applications);!k{return nil,false}
    if _,k=sourceFunctionDataBuildAxiomMetadata(o,w.metadata);!k{return nil,false}
    if _,k=sourceFunctionDataBuildAxiomsTail(o,w.axioms);!k{return nil,false}
    if !sourceFunctionDataAxiomsTailKnown(o){return nil,false}
    c.result=o.self
    return c.result,sourceFunctionDataInitialKnown(c.result)
}
func sourceFunctionDataInitialKnown(x *FunctionData)bool{
    if x==nil||x.sourceFunctionPrefix==nil{return false};o:=x.sourceFunctionPrefix
    if o.self!=x||!sourceFunctionDataAxiomsTailKnown(o)||o.arguments==nil||o.arguments.self!=o.arguments||o.arguments.prefix!=o||!o.arguments.arguments.Known()||!o.arguments.argumentsDuringVerification.Known()||!o.arguments.argumentExpsDuringVerification.Known()||!o.arguments.argumentExps.Known(){return false}
    return true
}
func sourceFunctionDataInitialSymbols(x *FunctionData)(function,limited,precondition *HeapDepFun,trigger *Fun,known bool){
    if !sourceFunctionDataInitialKnown(x){return nil,nil,nil,nil,false};o:=x.sourceFunctionPrefix
    return o.function,o.limited,o.precondition,o.stateless,true
}
func sourceFunctionDataInitialApplicationTerms(x *FunctionData)(function,limited,trigger,precondition *App,known bool){
    if !sourceFunctionDataInitialKnown(x){return nil,nil,nil,nil,false};a:=x.sourceFunctionPrefix.applications
    return a.function,a.limited,a.trigger,a.precondition,true
}
func sourceFunctionDataInitialFormalMap(x *FunctionData)(scala21318treeseqmap.SourceTypedTreeSeqMap[silver.AbstractLocalVar,*Var],bool){
    if !sourceFunctionDataInitialKnown(x){return scala21318treeseqmap.SourceTypedTreeSeqMap[silver.AbstractLocalVar,*Var]{},false}
    return x.sourceFunctionPrefix.formalArgs,true
}
func sourceFunctionDataInitialArguments(x *FunctionData)(sourcewriterlist.List[*Var],bool){
    if !sourceFunctionDataInitialKnown(x){return sourcewriterlist.List[*Var]{},false};return x.sourceFunctionPrefix.arguments.arguments,true
}
func sourceFunctionDataInitialAxiomPair(x *FunctionData,trigger bool)(*sourceFunctionDataAxiomPair,bool){
    if !sourceFunctionDataInitialKnown(x){return nil,false};a:=x.sourceFunctionPrefix.axioms
    if trigger{return a.triggerWithInfo,true};return a.limitedWithInfo,true
}
