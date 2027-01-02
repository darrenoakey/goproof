// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceQuantificationEffects struct{
    self *sourceQuantificationEffects
    forall *sourceForallModuleWitness
    module *sourceQuantificationModuleEffects
    transform *sourceTriggerTransformEffects
    sorts *sourceAtomicSortModuleWitness
    config func()(*Config,bool)
    useOldAxiomatization,maskHeapMode func(*Config)(*scallop.SourceScallopOption[bool],bool)
}
func(w *sourceQuantificationEffects)known()bool{
    return w!=nil&&w.self==w&&w.forall.known()&&w.module.known()&&w.transform.known()&&w.transform.apps.factories==w.module.factories&&w.sorts!=nil&&w.config!=nil&&w.useOldAxiomatization!=nil&&w.maskHeapMode!=nil
}
type sourceQuantificationMembers struct{
    q *ForallT;vars sourcewriterlist.List[*Var];body Term;triggers sourcewriterlist.List[*Trigger];name string;isGlobal bool;weight sourceoption.Option[int32]
}
type sourceQuantificationOwner struct{
    self *Quantification;members *sourceQuantificationMembers;sort Sort;effects *sourceQuantificationEffects
}
func sourceQuantificationKnown(x *Quantification)bool{
    if x==nil||x.Self()!=x||x.sourceQuantification==nil{return false}
    o:=x.sourceQuantification;m:=o.members
    if o.self!=x||!o.effects.known()||!sourceQuantificationModuleKnown(QuantificationObj,o.effects.module)||m==nil||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=m||!sourceForallModuleKnown(m.q)||m.q.sourceForall.witness!=o.effects.forall||x.q!=m.q||x.body!=m.body||!sourceSelectedTermKnown(m.body)||m.name!=x.name||m.isGlobal!=x.isGlobal||m.isGlobal||!m.weight.Known()||!m.weight.IsEmpty()||x.weight.IsDefined()||o.sort!=Bool||!sourceSortKnown(o.sort)||!m.vars.Known()||!m.triggers.Known()||m.vars.Len()!=len(x.vars)||m.triggers.Len()!=len(x.triggers){return false}
    i:=0;if !sourcewriterlist.Forall(m.vars,func(v *Var)bool{same:=sourceVarKnown(v)&&v==x.vars[i];i++;return same}){return false}
    i=0;return sourcewriterlist.Forall(m.triggers,func(t *Trigger)bool{same:=sourceTriggerKnown(t)&&t==x.triggers[i];i++;return same})
}
func sourceQuantificationConfigBool(w *sourceQuantificationEffects,get func(*Config)(*scallop.SourceScallopOption[bool],bool))(bool,bool){
    c,k:=w.config();if !k||c==nil{return false,false};o,k:=get(c);if !k||o==nil{return false,false};v,k:=o.ToOption();if !k||v.IsEmpty(){return false,false};return v.Get(),true
}
func sourceActualQuantification(m *sourceQuantificationMembers,w *sourceQuantificationEffects)(*Quantification,bool){
    if m==nil||!w.known()||!sourceForallModuleKnown(m.q)||!m.vars.Known()||!sourcewriterlist.Forall(m.vars,sourceVarKnown)||!sourceSelectedTermKnown(m.body)||!m.triggers.Known()||!sourcewriterlist.Forall(m.triggers,sourceTriggerKnown)||m.isGlobal||!m.weight.Known()||!m.weight.IsEmpty(){return nil,false}
    fields:=QuantificationFields{q:m.q,vars:m.vars.Values(),body:m.body,triggers:m.triggers.Values(),name:m.name,isGlobal:m.isGlobal,weight:rt.None[int]()}
    x:=&Quantification{QuantificationFields:fields};x.InitSelf(x)
    // Original BooleanTerm inherited eager sort, then independent fresh
    // equalityDefiningMembers Tuple7 of this actual constructor's fields.
    s,k:=sourceAtomicSort("Bool",w.sorts);if !k{return nil,false}
    members:=&sourceQuantificationMembers{m.q,m.vars,m.body,m.triggers,m.name,m.isGlobal,m.weight}
    x.initCF(x,members);x.sourceQuantification=&sourceQuantificationOwner{x,members,s,w}
    return x,sourceQuantificationKnown(x)
}
func sourceQuantificationApply(module *QuantificationObjT,q *ForallT,vars sourcewriterlist.List[*Var],body Term,triggers sourcewriterlist.List[*Trigger],name string,w *sourceQuantificationEffects)(*Quantification,bool){
    if !w.known()||!sourceQuantificationModuleKnown(module,w.module){return nil,false}
    // Actual named five-argument overload false then six-argument
    // canonical None, and original independent dynamic config reads.
    global:=false;weight:=sourceoption.None[int32]()
    return sourceQuantificationApplyFullSelected(module,q,vars,body,triggers,name,global,weight,w)
}
// Original six-argument overload with retained weight independently
// forwards actual false; unlike named overload it does not demand
// the companion's default None anew.
func sourceQuantificationApplyWeight(module *QuantificationObjT,q *ForallT,vars sourcewriterlist.List[*Var],body Term,triggers sourcewriterlist.List[*Trigger],name string,weight sourceoption.Option[int32],w *sourceQuantificationEffects)(*Quantification,bool){
    return sourceQuantificationApplyFullSelected(module,q,vars,body,triggers,name,false,weight,w)
}
func sourceQuantificationApplyFullSelected(module *QuantificationObjT,q *ForallT,vars sourcewriterlist.List[*Var],body Term,triggers sourcewriterlist.List[*Trigger],name string,global bool,weight sourceoption.Option[int32],w *sourceQuantificationEffects)(*Quantification,bool){
    if !w.known()||!sourceQuantificationModuleKnown(module,w.module)||global||!weight.Known()||!weight.IsEmpty(){return nil,false}
    old,k:=sourceQuantificationConfigBool(w,w.useOldAxiomatization);if !k{return nil,false}
    rewritten:=triggers
    if !old{
        rewritten,k=sourcewriterlist.FlatMapListIteratorQualified(triggers,func(t *Trigger)(sourcewriterlist.List[*Trigger],bool){return sourceTriggerTransformSeqTerms(t,w.transform)});if !k{return nil,false}
        mask,k:=sourceQuantificationConfigBool(w,w.maskHeapMode);if !k||mask{return nil,false} // positive mask filtering held
    }
    args:=&sourceQuantificationMembers{q,vars,body,rewritten,name,global,weight}
    fly,k:=w.module.factories.useFlyweight();if !k||fly{return nil,false}
    return sourceActualQuantification(args,w)
}

// Original concrete copy(name=...) invokes actual companion full apply
// with independent retained primary values and selected trigger/factory path.
func sourceQuantificationCopyName(x *Quantification,name string)(*Quantification,bool){
    if !sourceQuantificationKnown(x){return nil,false}
    o:=x.sourceQuantification;m:=o.members
    module,k:=sourceQuantificationModule(o.effects.module);if !k{return nil,false}
    return sourceQuantificationApplyFullSelected(module,m.q,m.vars,m.body,m.triggers,name,m.isGlobal,m.weight,o.effects)
}

func sourceForallApply(f *ForallT,vars sourcewriterlist.List[*Var],body Term,trigger *Trigger,w *sourceQuantificationEffects)(*Quantification,bool){
    if !w.known()||!sourceForallModuleKnown(f)||f.sourceForall.witness!=w.forall{return nil,false}
    // Original overload without explicit name demands retained Forall
    // defaultName only after all external arguments have been evaluated.
    name,k:=sourceForallDefaultName(f);if !k{return nil,false}
    module,k:=sourceQuantificationModule(w.module);if !k{return nil,false}
    q,k:=sourceForallModule(w.forall);if !k{return nil,false}
    triggers:=sourcewriterlist.Cons(trigger,sourcewriterlist.Nil[*Trigger]())
    return sourceQuantificationApply(module,q,vars,body,triggers,name,w)
}
// Actual original Seq[Trigger] overload, no new singleton cons.
func sourceForallApplyTriggers(f *ForallT,vars sourcewriterlist.List[*Var],body Term,triggers sourcewriterlist.List[*Trigger],w *sourceQuantificationEffects)(*Quantification,bool){
 if !w.known()||!sourceForallModuleKnown(f)||f.sourceForall.witness!=w.forall||!triggers.Known(){return nil,false}
 name,k:=sourceForallDefaultName(f);if !k{return nil,false}
 module,k:=sourceQuantificationModule(w.module);if !k{return nil,false}
 q,k:=sourceForallModule(w.forall);if !k{return nil,false}
 return sourceQuantificationApply(module,q,vars,body,triggers,name,w)
}
func(x *Quantification)requireSourceQuantification(){if !sourceQuantificationKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source Quantification"})}}
func(x *Quantification)requireOrdinarySourceQuantification(){if x.sourceQuantification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Quantification native entry held"})}}
func sourceQuantificationNativeInputs(q Quantifier,vars []*Var,body Term,triggers []*Trigger){
    if f,k:=q.(*ForallT);k&&f!=nil&&f.sourceForall!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Forall native argument held"})}
    for _,v:=range vars{sourceTermNativeGuard(v)};sourceTermNativeGuard(body);for _,t:=range triggers{if t!=nil{t.requireOrdinaryTrigger()}}
}
