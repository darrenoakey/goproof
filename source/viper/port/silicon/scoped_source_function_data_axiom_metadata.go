// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import "gobra-direct/viper/silver"

type sourceFunctionDataAxiomMetadataEffects struct{
    self *sourceFunctionDataAxiomMetadataEffects
    stringInfo *silver.ScopedSourceSiliconStringInfoWitness
    origin *silver.ScopedSourceSiliconOriginWitness
    axiom *sourceAnalysisAxiomWitness
    expInfo *silver.ScopedSourceSiliconExpInfoWitness
    join *silver.ScopedSourceSiliconJoinWitness
}
type sourceFunctionDataAxiomMetadata struct{
    self *sourceFunctionDataAxiomMetadata
    prefix *sourceFunctionDataPrefix
    effects *sourceFunctionDataAxiomMetadataEffects
    body,auxiliary *DependencyAnalysisAxiomInfo
}
func(w *sourceFunctionDataAxiomMetadataEffects)known()bool{
    return w!=nil&&w.self==w&&w.stringInfo!=nil&&w.origin!=nil&&w.axiom!=nil&&w.axiom.self==w.axiom
}
func sourceFunctionDataDefaultInfo(o *sourceFunctionDataPrefix)(*NoopAnalysisInfosT,bool){
    if o==nil||o.analysis==nil||o.analysis.self!=o.analysis||o.analysis.prefix!=o||o.analysis.enabled{return nil,false}
    n:=o.analysis.defaultInfo
    return n,n!=nil&&n.sourceNoop!=nil&&sourceNoopAnalysisKnown(n,n.sourceNoop.witness)
}
func sourceFunctionDataNamedInfo(o *sourceFunctionDataPrefix,w *sourceFunctionDataAxiomMetadataEffects,description string,trigger bool)(*NoopAnalysisInfosT,bool){
    // Receiver is selected before the actual fresh source-info and stable
    // origin arguments, independent even when implementation is Noop.
    n,k:=sourceFunctionDataDefaultInfo(o);if !k{return nil,false}
    info,k:=silver.ScopedSourceSiliconNewStringDependencyInfo(description,w.stringInfo);if !k{return nil,false}
    var origin silver.OriginType
    if trigger{origin,k=silver.ScopedSourceSiliconOriginTrigger(w.origin)}else{origin,k=silver.ScopedSourceSiliconOriginInternal(w.origin)}
    if !k{return nil,false}
    result,k:=n.WithInfo2(info,origin).(*NoopAnalysisInfosT)
    return result,k&&result==n
}
func sourceFunctionDataAxiomMember(o *sourceFunctionDataPrefix)(string,bool){
    return o.self.programFunction.Name(),true
}
func sourceFunctionDataBuildAxiomMetadata(o *sourceFunctionDataPrefix,w *sourceFunctionDataAxiomMetadataEffects)(*sourceFunctionDataAxiomMetadata,bool){
    if !sourceFunctionDataPrefixKnown(o)||o.applications==nil||o.applications.self!=o.applications||o.applications.prefix!=o||o.metadata!=nil||!w.known(){return nil,false}
    body,k:=silver.ScopedSourceSiliconFunctionBody(o.self.programFunction);if !k{return nil,false}
    var info *NoopAnalysisInfosT
    if body.IsDefined(){info,k=sourceFunctionDataPositiveBodyInfo(o,w)}else{info,k=sourceFunctionDataNamedInfo(o,w,"unverified function body",false)}
    if !k{return nil,false}
    m:=&sourceFunctionDataAxiomMetadata{prefix:o,effects:w};m.self=m
    m.body,k=sourceAnalysisAxiomInfoApply(w.axiom,func()(*NoopAnalysisInfosT,bool){return info,true},func()(string,bool){return sourceFunctionDataAxiomMember(o)});if !k{return nil,false}
    // For the independent auxiliary expression the companion receiver
    // precedes the complete withInfo first argument.
    m.auxiliary,k=sourceAnalysisAxiomInfoApply(w.axiom,func()(*NoopAnalysisInfosT,bool){return sourceFunctionDataNamedInfo(o,w,"Auxiliary Axiom",false)},func()(string,bool){return sourceFunctionDataAxiomMember(o)});if !k{return nil,false}
    o.metadata=m;return m,true
}
func sourceFunctionDataActualBody(o *sourceFunctionDataPrefix)(silver.Exp,bool){
    v,k:=silver.ScopedSourceSiliconFunctionBody(o.self.programFunction);if !k||v.IsEmpty(){return nil,false};return v.Get(),true
}
func sourceFunctionDataPositiveBodyInfo(o *sourceFunctionDataPrefix,w *sourceFunctionDataAxiomMetadataEffects)(*NoopAnalysisInfosT,bool){
    // Receiver defaultAnalysisInfo followed by independent body getter
    // for Info, then separate body getter as the second argument.
    n,k:=sourceFunctionDataDefaultInfo(o);if !k{return nil,false}
    first,k:=sourceFunctionDataActualBody(o);if !k{return nil,false};i:=first.Info()
    second,k:=sourceFunctionDataActualBody(o);if !k{return nil,false}
    a,k:=n.AddInfo(i,second).(*NoopAnalysisInfosT);if !k||a!=n{return nil,false}
    // withJoinInfo receiver is the retained addInfo result, the source
    // SimpleDependencyAnalysisJoin companion before the complete nested
    // createAnalysisSourceInfo expression and its third body getter.
    join,k:=silver.ScopedSourceSiliconNewSinkDownJoin(func()(silver.DependencyAnalysisSourceInfo,bool){
        return silver.ScopedSourceSiliconCreateAnalysisExpInfo(func()(silver.Exp,bool){return sourceFunctionDataActualBody(o)},w.expInfo)
    },w.join);if !k{return nil,false}
    result,k:=a.WithJoinInfo(join).(*NoopAnalysisInfosT);return result,k&&result==a
}
