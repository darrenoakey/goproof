// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original BuiltinDomainsContributor translateAxiom term.transform
// and state.utils.transform selected actual terms, explicit recursion.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceBuiltinAxiomTransformEffects struct{
    self *sourceBuiltinAxiomTransformEffects
    quantification *sourceQuantificationEffects
    apps *sourceAppFactoryEffects
    trigger *sourceTriggerWitness
    sorts *sourceAtomicSortModuleWitness
    preClass,recursiveClass,equalsModule func()bool
    postEmpty func()(any,bool)
    postKnown func(any)bool
}
func(w *sourceBuiltinAxiomTransformEffects)known()bool{return w!=nil&&w.self==w&&w.quantification.known()&&w.apps.known()&&w.apps.factories==w.quantification.module.factories&&w.trigger!=nil&&w.trigger.self==w.trigger&&w.sorts!=nil&&w.preClass!=nil&&w.recursiveClass!=nil&&w.equalsModule!=nil&&w.postEmpty!=nil&&w.postKnown!=nil}
type sourceBuiltinAxiomTransformState struct{self *sourceBuiltinAxiomTransformState;effects *sourceBuiltinAxiomTransformEffects;domainName string;post any;active map[Term]bool}
func(s *sourceBuiltinAxiomTransformState)selected(t Term)bool{
    if s==nil||s.self!=s||!s.effects.known()||!s.effects.postKnown(s.post){return false}
    if q,k:=t.(*Quantification);k{return sourceQuantificationKnown(q)}
    return sourceSelectedTermKnown(t)
}
func(s *sourceBuiltinAxiomTransformState)pre(t Term)(Term,bool){
    if !s.selected(t){return nil,false};w:=s.effects
    // Original pre.applyOrElse matches Quantification named case
    // before Equals extractor. Actual retained primary tuple.
    if q,k:=t.(*Quantification);k{
        if _,k:=sourceQuantificationModule(w.quantification.module);!k{return nil,false}
        extracted:=sourceoption.Some(q.sourceQuantification.members);m:=extracted.Get()
        if m.name!=""{return sourceQuantificationCopyName(q,s.domainName+"_"+m.name)}
        return t,true
    }
    var a,b Term
    switch x:=t.(type){
    case *BuiltinEquals:if !w.equalsModule(){return nil,false};a,b=x.P0(),x.P1()
    case *CustomEquals:if !w.equalsModule(){return nil,false};a,b=x.P0(),x.P1()
    default:return t,true
    }
    // Actual Equals.unapply fresh Some(fresh Tuple2), then actual
    // BuiltinEquals companion before applying captured operands.
    pair:=sourceoption.Some(&sourceBuiltinEqualsMembers{a,b}).Get()
    if !sourceSelectedFactoryModule(BuiltinEqualsObj,w.apps.factories){return nil,false}
    return sourceBuiltinEqualsApply(BuiltinEqualsObj,pair.left,pair.right,w.apps.factories,w.sorts)
}
func(s *sourceBuiltinAxiomTransformState)trigger(t *Trigger)(*Trigger,bool){
    if !sourceTriggerKnown(t)||!sourceTriggerModule(s.effects.trigger){return nil,false}
    args,k:=sourcewriterlist.MapQualified(t.sourceTrigger.p,s.visit);if !k{return nil,false}
    return sourceActualTrigger(args,s.effects.trigger)
}
func(s *sourceBuiltinAxiomTransformState)recurse(t Term)(Term,bool){
    w:=s.effects;f:=w.apps.factories
    switch x:=t.(type){
    case *Var,*IntLiteral:return t,true
    case *Quantification:
        // Actual extractor then separate Quantification apply receiver.
        module,k:=sourceQuantificationModule(w.quantification.module);if !k{return nil,false}
        extracted:=sourceoption.Some(x.sourceQuantification.members);m:=extracted.Get()
        module,k=sourceQuantificationModule(w.quantification.module);if !k{return nil,false}
        vars,k:=sourcewriterlist.MapQualified(m.vars,func(v *Var)(*Var,bool){r,k:=s.visit(v);if !k{return nil,false};q,k:=r.(*Var);return q,k});if !k{return nil,false}
        body,k:=s.visit(m.body);if !k{return nil,false}
        triggers,k:=sourcewriterlist.MapQualified(m.triggers,s.trigger);if !k{return nil,false}
        return sourceQuantificationApplyFullSelected(module,m.q,vars,body,triggers,m.name,m.isGlobal,m.weight,w.quantification)
    case *App:
        if !sourceSelectedFactoryModule(AppObj,f){return nil,false}
        extracted:=sourceoption.Some(x.sourceApp.members);m:=extracted.Get()
        if !sourceSelectedFactoryModule(AppObj,f){return nil,false}
        args,k:=sourcewriterlist.MapQualified(m.args,s.visit);if !k{return nil,false}
        return sourceAppApply(AppObj,m.applicable,args,w.apps)
    case *BuiltinEquals:
        if !sourceSelectedFactoryModule(BuiltinEqualsObj,f){return nil,false}
        extracted:=sourceoption.Some(x.sourceBuiltinEquals.members);m:=extracted.Get()
        left,k:=s.visit(m.left);if !k{return nil,false}
        right,k:=s.visit(m.right);if !k{return nil,false}
        // Original assert(t0New.sort == t0.sort) only then
        // independent companion apply. Error formatting held.
        newSort,oldSort:=left.Sort(),m.left.Sort()
        same,k:=sourceSortEqual(newSort,oldSort);if !k||!same{return nil,false}
        if !sourceSelectedFactoryModule(BuiltinEqualsObj,f){return nil,false}
        return sourceBuiltinEqualsApply(BuiltinEqualsObj,left,right,f,w.sorts)
    default:return nil,false
    }
}
func(s *sourceBuiltinAxiomTransformState)visit(t Term)(Term,bool){
    if !s.selected(t)||s.active[t]{return nil,false}
    s.active[t]=true;defer delete(s.active,t)
    before,k:=s.pre(t);if !k{return nil,false}
    // Original recursive(term) explicit _=>true, original operand;
    // actual recurse(beforeRecursion), then empty post.applyOrElse.
    if !s.selected(t){return nil,false}
    after,k:=s.recurse(before);if !k||!s.effects.postKnown(s.post){return nil,false}
    return after,true
}
func sourceBuiltinAxiomTransform(t Term,name string,w *sourceBuiltinAxiomTransformEffects)(Term,bool){
    if !w.known()||!w.preClass()||!w.recursiveClass(){return nil,false}
    post,k:=w.postEmpty();if !k||!w.postKnown(post){return nil,false}
    s:=&sourceBuiltinAxiomTransformState{effects:w,domainName:name,post:post,active:make(map[Term]bool)};s.self=s
    return s.visit(t)
}
