// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ExpressionTranslator quantified branch selected Forall/List.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceExpressionQuantificationEffects struct{
    self *sourceExpressionQuantificationEffects;quant *sourceQuantificationEffects
    weightedClassTag,annotationClassTag func()bool
}
func(q *sourceExpressionQuantificationEffects)known(w *sourceSelectedExpressionTranslatorEffects)bool{
    return q!=nil&&q.self==q&&q.quant.known()&&q.weightedClassTag!=nil&&q.annotationClassTag!=nil&&q.quant.module.factories==w.domain.functions&&q.quant.sorts==w.leaf.vars.modules
}
func sourceTranslateSelectedForall(owner *DefaultDomainsTranslator,x *silver.Forall,toSort func(silver.Type)(Sort,bool),f func(silver.Exp)(Term,bool),w *sourceSelectedExpressionTranslatorEffects)(Term,bool){
    if !sourceDomainsTranslatorKnown(owner)||!silver.ScopedSourceSiliconForallKnown(x)||!w.known()||!w.quantification.known(w)||f==nil||toSort==nil{return nil,false}
    q:=w.quantification.quant
    if owner.sourceDomainsTranslator.effects.quantification!=q{return nil,false}
    // Original eQuant/qantOp/eTriggers tuple: Forall term module before
    // independent actual AST triggers field occurrence.
    forall,k:=sourceForallModule(q.forall);if !k{return nil,false}
    triggers,k:=silver.ScopedSourceSiliconForallTriggers(x);if !k{return nil,false}
    tuple:=&struct{exp *silver.Forall;quantifier *ForallT;triggers sourcewriterlist.List[*silver.Trigger]}{x,forall,triggers}
    body,vars,k:=silver.ScopedSourceSiliconForallBodyVars(tuple.exp);if !k{return nil,false}
    translatedTriggers,k:=sourcewriterlist.MapQualified(tuple.triggers,func(t *silver.Trigger)(*Trigger,bool){
        // Original actual Trigger receiver before triggerSet.exps map.
        if !sourceTriggerModule(q.transform.trigger){return nil,false}
        terms,k:=silver.ScopedSourceLibraryTriggerTerms(t);if !k{return nil,false}
        mapped,k:=sourcewriterlist.MapQualified(terms,func(e silver.Exp)(Term,bool){
            term,k:=f(e);if !k||!sourceSelectedTermKnown(term){return nil,false}
            if app,k:=term.(*App);k{
                // Original App extractor actual independent module
                // before nested HeapDepFun pattern; replacement held.
                if !sourceSelectedFactoryModule(AppObj,w.domain.functions){return nil,false}
                m:=sourceoption.Some(app.sourceApp.members).Get();if _,heap:=m.applicable.(*HeapDepFun);heap{return nil,false}
            }
            return term,true
        });if !k{return nil,false}
        return sourceActualTrigger(mapped,q.transform.trigger)
    });if !k{return nil,false}
    if !silver.ScopedSourceSiliconForallNoneWeight(tuple.exp,w.quantification.weightedClassTag,w.quantification.annotationClassTag){return nil,false}
    weight:=sourceoption.None[int32]()
    // Original Quantification receiver before complete vars.map, then
    // independent f(body), retained triggers/name/false/weight.
    module,k:=sourceQuantificationModule(q.module);if !k{return nil,false}
    mappedVars,k:=sourcewriterlist.MapQualified(vars,func(v *silver.LocalVar)(*Var,bool){
        term,k:=sourceTranslateSelectedLeaf(v,toSort,w.leaf);if !k{return nil,false};actual,k:=term.(*Var);return actual,k
    });if !k{return nil,false}
    mappedBody,k:=f(body);if !k{return nil,false}
    return sourceQuantificationApplyFullSelected(module,tuple.quantifier,mappedVars,mappedBody,translatedTriggers,"",false,weight,q)
}
