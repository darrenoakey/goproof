// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt")
type sourceQuantificationModuleEffects struct{
    self *sourceQuantificationModuleEffects
    factories *sourceSelectedFactoryWitness
    atomicClass func()bool
    atomicZero func()(any,bool)
    atomicKnown func(any)bool
    generator *sourceTriggerGeneratorEffects
}
type sourceQuantificationModuleOwner struct{
    self *QuantificationObjT;effects *sourceQuantificationModuleEffects
    idCounter any
    triggerGenerator *TriggerGenerator
}
func(w *sourceQuantificationModuleEffects)known()bool{return w!=nil&&w.self==w&&w.factories.known()&&w.atomicClass!=nil&&w.atomicZero!=nil&&w.atomicKnown!=nil&&w.generator.known()}
func sourceQuantificationModuleKnown(o *QuantificationObjT,w *sourceQuantificationModuleEffects)bool{
    if o==nil||o!=QuantificationObj||o.sourceQuantificationModule==nil||!w.known()||!sourceSelectedFactoryKnown(o,w.factories){return false}
    m:=o.sourceQuantificationModule
    return m.self==o&&m.effects==w&&m.idCounter!=nil&&w.atomicKnown(m.idCounter)&&sourceTriggerGeneratorKnown(m.triggerGenerator)&&m.triggerGenerator.sourceGenerator.effects==w.generator
}
func sourceQuantificationModule(w *sourceQuantificationModuleEffects)(*QuantificationObjT,bool){
    if !w.known(){return nil,false}
    o:=QuantificationObj
    first,k:=w.factories.access(o);if !k{return nil,false}
    if !first{return o,sourceQuantificationModuleKnown(o,w)}
    if o.sourceModule!=nil||o.sourceQuantificationModule!=nil||o.sourceQuantificationNativeAccessed{return nil,false}
    // Original inherited factory construction first actual TrieMap,
    // then private eager AtomicInteger() and new TriggerGenerator.
    pool,k:=sourceNewVarTrieMap(w.factories.poolEffects);if !k{return nil,false}
    if !w.atomicClass(){return nil,false};a,k:=w.atomicZero();if !k||a==nil||!w.atomicKnown(a){return nil,false}
    g,k:=sourceNewTriggerGenerator(w.generator);if !k{return nil,false}
    o.sourceModule=&sourceSelectedFactoryOwner{o,w.factories,pool}
    o.sourceQuantificationModule=&sourceQuantificationModuleOwner{o,w,a,g}
    return o,sourceQuantificationModuleKnown(o,w)
}
func(o *QuantificationObjT)requireOrdinaryQuantificationModule(){
    if o.sourceModule!=nil||o.sourceQuantificationModule!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Quantification module native entry held"})};o.sourceQuantificationNativeAccessed=true
}
func(o *QuantificationObjT)Unapply(q *Quantification)rt.Option[quantificationMembers]{
    o.requireOrdinaryQuantificationModule();sourceTermNativeGuard(q);return o.condFlyweightFactoryBase.Unapply(q)
}
