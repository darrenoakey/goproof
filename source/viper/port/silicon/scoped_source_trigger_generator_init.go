// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import "gobra-direct/viper/silver"
type sourceTriggerGeneratorEffects struct{
    self *sourceTriggerGeneratorEffects
    class func()bool
    classTag func(string)(any,bool)
    knownTag func(string,any)bool
    generic *silver.ScopedSourceGenericTriggerInitWitness
    advancedClass func()bool
}
type sourceTriggerGeneratorAdvancedPF struct{
    self *sourceTriggerGeneratorAdvancedPF
    // Original fresh anonymous PF is retained with separately callable
    // class-test probe and application. Wider source term owners held.
    probe func(Term)(bool,bool)
    apply func(Term)(bool,bool)
}
type sourceTriggerGeneratorOwner struct{
    self *TriggerGenerator;effects *sourceTriggerGeneratorEffects
    tags [3]any
    advanced *sourceTriggerGeneratorAdvancedPF
}
func(w *sourceTriggerGeneratorEffects)known()bool{
    return w!=nil&&w.self==w&&w.class!=nil&&w.classTag!=nil&&w.knownTag!=nil&&w.generic!=nil&&w.advancedClass!=nil
}
func sourceNewTriggerGenerator(w *sourceTriggerGeneratorEffects)(*TriggerGenerator,bool){
    if !w.known()||!w.class(){return nil,false}
    x:=&TriggerGenerator{};x.InitSelf(x)
    o:=&sourceTriggerGeneratorOwner{self:x,effects:w}
    // Actual implicit superclass argument order Exp=Term, Var, Quantification,
    // independently retained original ClassTag occurrences.
    for i,name:=range [3]string{"Term","Var","Quantification"}{
        tag,k:=w.classTag(name);if !k||!w.knownTag(name,tag){return nil,false};o.tags[i]=tag
    }
    if !silver.ScopedSourceInitGenericTriggerGenerator(&x.GenericTriggerGeneratorBase,x,w.generic){return nil,false}
    // Original concrete eager anonymous advancedIsForbiddenInTrigger PF.
    if !w.advancedClass(){return nil,false}
    p:=&sourceTriggerGeneratorAdvancedPF{};p.self=p
    p.probe=func(t Term)(bool,bool){
        if !sourceSelectedTermKnown(t){return false,false}
        // Selected Var, IntLiteral, App, BuiltinEquals known not Plus/Minus.
        return false,true
    }
    p.apply=func(t Term)(bool,bool){return false,false} // selected no-match application held
    o.advanced=p;x.sourceGenerator=o
    return x,sourceTriggerGeneratorKnown(x)
}
func sourceTriggerGeneratorKnown(x *TriggerGenerator)bool{
    if x==nil||x.Self()!=x||x.sourceGenerator==nil{return false};o:=x.sourceGenerator;w:=o.effects
    if o.self!=x||!w.known()||!silver.ScopedSourceGenericTriggerInitiallyKnown(&x.GenericTriggerGeneratorBase,x,w.generic)||o.advanced==nil||o.advanced.self!=o.advanced||o.advanced.probe==nil||o.advanced.apply==nil{return false}
    for i,name:=range [3]string{"Term","Var","Quantification"}{if !w.knownTag(name,o.tags[i]){return false}}
    return true
}
func(x *TriggerGenerator)requireOrdinarySourceTriggerGenerator(){if x.sourceGenerator!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source TriggerGenerator native entry held"})}}
