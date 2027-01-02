// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceTriggerTransformEffects struct{
    self *sourceTriggerTransformEffects
    trigger *sourceTriggerWitness
    apps *sourceAppFactoryEffects
    preClass func()bool
    recursiveClass func()bool
    postEmpty func()(any,bool)
    postKnown func(any)bool
    // Actual source receiver runtime class identities; no raw native equals.
    sameClass func(any,any)(bool,bool)
}
func(w *sourceTriggerTransformEffects)known()bool{return w!=nil&&w.self==w&&w.trigger!=nil&&w.trigger.self==w.trigger&&w.apps.known()&&w.preClass!=nil&&w.recursiveClass!=nil&&w.postEmpty!=nil&&w.postKnown!=nil&&w.sameClass!=nil}
type sourceTriggerTransformNoSeq struct{
    self *sourceTriggerTransformNoSeq;effects *sourceTriggerTransformEffects
    post any
}
func(s *sourceTriggerTransformNoSeq)selected(t Term)bool{
    if s==nil||s.self!=s||!s.effects.known()||!s.effects.postKnown(s.post){return false}
    switch x:=t.(type){case *Var:return sourceVarKnown(x);case *IntLiteral:return sourceIntLiteralKnown(x);case *App:return sourceAppKnown(x)}
    return false
}
func(s *sourceTriggerTransformNoSeq)visit(t Term)(Term,bool){
    if !s.selected(t){return nil,false}
    // Original SeqIn PF applyOrElse selected known no-match, then separate
    // recursive predicate !pre.isDefinedAt(original), then actual recurse.
    before:=t
    if !s.selected(t){return nil,false}
    var after Term
    switch x:=before.(type){
    case *Var,*IntLiteral:after=before
    case *App:
        f:=s.effects.apps.factories
        // Original App extractor companion and independent Some of the
        // exact existing equality tuple, then independent App apply receiver.
        if !sourceSelectedFactoryModule(AppObj,f){return nil,false}
        extracted:=sourceoption.Some(x.sourceApp.members)
        members:=extracted.Get()
        if !sourceSelectedFactoryModule(AppObj,f){return nil,false}
        args,k:=sourcewriterlist.MapQualified(members.args,s.visit);if !k{return nil,false}
        out,k:=sourceAppApply(AppObj,members.applicable,args,s.effects.apps);if !k{return nil,false};after=out
    default:return nil,false
    }
    // Actual post PartialFunction.empty.applyOrElse result identity.
    return after,s.effects.postKnown(s.post)
}
func sourceTriggerTransformTerm(t Term,w *sourceTriggerTransformEffects)(Term,bool){
    // Per original _.transform{case SeqIn ...}() fresh rule and default
    // recursion closure, independent default empty post, then state.utils
    // module before entering original transform body. Nested go reuses them.
    if !w.known()||!w.preClass()||!w.recursiveClass(){return nil,false}
    post,k:=w.postEmpty();if !k||!w.postKnown(post){return nil,false}
    s:=&sourceTriggerTransformNoSeq{effects:w,post:post};s.self=s
    if !w.apps.utilsModule(){return nil,false}
    return s.visit(t)
}
func sourceTriggerTransformedTermEqual(a,b Term,w *sourceTriggerTransformEffects)(bool,bool){
    if !sourceSelectedTermKnown(a)||!sourceSelectedTermKnown(b){return false,false}
    // Universal reference equality is evaluated before virtual equals.
    if a==b{return true,true}
    x,ak:=a.(*App);y,bk:=b.(*App);if !ak||!bk{return false,false}
    // Original ConditionalFlyweight.equals first current config; selected
    // false then exact class identity and independent structural tuple.
    fly,k:=w.apps.factories.useFlyweight();if !k{return false,false};if fly{return false,true}
    same,k:=w.sameClass(x,y);if !k||!same{return same,k}
    left,right:=x.sourceApp.members,y.sourceApp.members
    if left.applicable!=right.applicable{return false,false} // other function equality held
    return sourcewriterlist.Equal(left.args,right.args,func(a,b Term)(bool,bool){return sourceTriggerTransformedTermEqual(a,b,w)})
}
func sourceTriggerTransformEquals(a,b *Trigger,w *sourceTriggerTransformEffects)(bool,bool){
    if !sourceTriggerKnown(a)||!sourceTriggerKnown(b){return false,false}
    if a==b{return true,true}
    // Original StructuralEqualityUnaryOp: other.getClass before this.getClass.
    same,k:=w.sameClass(b,a);if !k||!same{return same,k}
    return sourcewriterlist.Equal(a.sourceTrigger.p,b.sourceTrigger.p,func(a,b Term)(bool,bool){return sourceTriggerTransformedTermEqual(a,b,w)})
}
func sourceTriggerTransformSeqTerms(t *Trigger,w *sourceTriggerTransformEffects)(sourcewriterlist.List[*Trigger],bool){
    var no sourcewriterlist.List[*Trigger]
    if !w.known()||!sourceTriggerKnown(t)||!sourceTriggerModule(w.trigger){return no,false}
    // Original Trigger companion before complete source p.map, then
    // actual fresh Trigger and distinct structural inequality demand.
    p,k:=sourcewriterlist.MapQualified(t.sourceTrigger.p,func(e Term)(Term,bool){return sourceTriggerTransformTerm(e,w)});if !k{return no,false}
    transformed,k:=sourceActualTrigger(p,w.trigger);if !k{return no,false}
    eq,k:=sourceTriggerTransformEquals(transformed,t,w);if !k{return no,false}
    if !eq{return sourcewriterlist.Literal(t,transformed),true}
    return sourcewriterlist.Literal(t),true
}
