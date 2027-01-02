// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import "gobra-direct/viper/deps/sourcewritervec"

type sourceFunctionDataAxiomTailEffects struct{
    self *sourceFunctionDataAxiomTailEffects
    quantification *sourceQuantificationEffects
    vectorModule func()bool
}
// Original Tuple2[Term,DependencyAnalysisAxiomInfo] is covariant in
// its first argument; the concrete pair remains the same object when
// included in the supporter emitted sequence. No replacement pair.
type sourceFunctionDataAxiomPair = sourceFunctionsSupporterAxiomPair
type sourceFunctionDataEagerAxioms struct{
    self *sourceFunctionDataEagerAxioms;prefix *sourceFunctionDataPrefix
    effects *sourceFunctionDataAxiomTailEffects
    limitedWithInfo,triggerWithInfo *sourceFunctionDataAxiomPair
    limited,trigger *Quantification
    verificationFailures sourcewritervec.SourceWriterEffectVector[FatalResult]
    phase int32
    firstAdvance,secondAdvance *sourceRecorderHandlerMergePending
}
func(w *sourceFunctionDataAxiomTailEffects)known(o *sourceFunctionDataPrefix)bool{
    return w!=nil&&w.self==w&&w.quantification.known()&&w.quantification.module.factories==o.effects.versions.factories&&w.quantification.sorts==o.effects.symbol.modules&&w.vectorModule!=nil
}
func sourceFunctionDataMetadataKnown(o *sourceFunctionDataPrefix)bool{
    if o==nil||o.metadata==nil{return false};m:=o.metadata
    return m.self==m&&m.prefix==o&&m.effects.known()&&sourceAnalysisAxiomInfoKnown(m.body)&&sourceAnalysisAxiomInfoKnown(m.auxiliary)
}
func sourceFunctionDataApplicationsKnown(o *sourceFunctionDataPrefix)bool{
    if o==nil||o.applications==nil{return false};a:=o.applications
    return a.self==a&&a.prefix==o&&sourceAppKnown(a.function)&&sourceAppKnown(a.limited)&&sourceAppKnown(a.trigger)&&sourceAppKnown(a.precondition)
}
func sourceFunctionDataAxiomsTailKnown(o *sourceFunctionDataPrefix)bool{
    if !sourceFunctionDataPrefixKnown(o)||!sourceFunctionDataMetadataKnown(o)||!sourceFunctionDataApplicationsKnown(o)||o.axioms==nil{return false};a:=o.axioms
    return a.self==a&&a.prefix==o&&a.effects.known(o)&&a.limitedWithInfo!=nil&&a.triggerWithInfo!=nil&&a.limitedWithInfo.term==a.limited&&a.triggerWithInfo.term==a.trigger&&sourceQuantificationKnown(a.limited)&&sourceQuantificationKnown(a.trigger)&&sourceAnalysisAxiomInfoKnown(a.limitedWithInfo.info)&&sourceAnalysisAxiomInfoKnown(a.triggerWithInfo.info)&&a.verificationFailures.Known()&&a.verificationFailures.Len()==0&&a.phase==0&&o.self.phase==0
}
func sourceFunctionDataBuildAxiomsTail(o *sourceFunctionDataPrefix,w *sourceFunctionDataAxiomTailEffects)(*sourceFunctionDataEagerAxioms,bool){
    if !sourceFunctionDataPrefixKnown(o)||!sourceFunctionDataApplicationsKnown(o)||!sourceFunctionDataMetadataKnown(o)||o.arguments==nil||o.arguments.self!=o.arguments||o.arguments.prefix!=o||o.axioms!=nil||!w.known(o){return nil,false}
    q:=w.quantification;m:=o.metadata.effects
    a:=&sourceFunctionDataEagerAxioms{prefix:o,effects:w};a.self=a
    // Original limitedAxiomWithInfo Tuple2 first argument: Forall
    // receiver before arguments, independent BuiltinEquals receiver
    // and Apps, then independent Trigger receiver/application.
    f,k:=sourceForallModule(q.forall);if !k{return nil,false};args:=o.arguments.arguments
    if !sourceSelectedFactoryModule(BuiltinEqualsObj,q.module.factories){return nil,false}
    eq,k:=sourceBuiltinEqualsApply(BuiltinEqualsObj,o.applications.limited,o.applications.function,q.module.factories,q.sorts);if !k{return nil,false}
    if !sourceTriggerModule(q.transform.trigger){return nil,false}
    t,k:=sourceTriggerApplyTerm(o.applications.function,q.transform.trigger);if !k{return nil,false}
    l,k:=sourceForallApply(f,args,eq,t,q);if !k{return nil,false}
    li,k:=sourceAnalysisAxiomInfoApply(m.axiom,func()(*NoopAnalysisInfosT,bool){return sourceFunctionDataNamedInfo(o,m,"Limited Axiom",false)},func()(string,bool){return sourceFunctionDataAxiomMember(o)});if !k{return nil,false}
    a.limitedWithInfo=&sourceFunctionDataAxiomPair{l,li}
    a.limited,k=a.limitedWithInfo.term.(*Quantification);if !k{return nil,false}
    // Original independent triggerAxiomWithInfo Tuple2, exact
    // stateless trigger application then limited-function trigger.
    f,k=sourceForallModule(q.forall);if !k{return nil,false};args=o.arguments.arguments;body:=o.applications.trigger
    if !sourceTriggerModule(q.transform.trigger){return nil,false}
    t,k=sourceTriggerApplyTerm(o.applications.limited,q.transform.trigger);if !k{return nil,false}
    r,k:=sourceForallApply(f,args,body,t,q);if !k{return nil,false}
    ri,k:=sourceAnalysisAxiomInfoApply(m.axiom,func()(*NoopAnalysisInfosT,bool){return sourceFunctionDataNamedInfo(o,m,"Trigger Axiom",true)},func()(string,bool){return sourceFunctionDataAxiomMember(o)});if !k{return nil,false}
    a.triggerWithInfo=&sourceFunctionDataAxiomPair{r,ri};a.trigger,k=a.triggerWithInfo.term.(*Quantification);if !k{return nil,false}
    // Last two eager class-body fields. Later original Lazy fields stay
    // untouched and phase/mutation consumers are separately held.
    if !w.vectorModule(){return nil,false}
    a.verificationFailures=sourcewritervec.EmptySourceVector[FatalResult]();a.phase=0;o.self.phase=0
    o.axioms=a
    return a,sourceFunctionDataAxiomsTailKnown(o)
}
