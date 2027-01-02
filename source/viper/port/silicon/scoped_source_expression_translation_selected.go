// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ExpressionTranslator.translate(toSort)(exp), selected recursive cases.
package silicon
import "gobra-direct/viper/silver"
type sourceSelectedExpressionTranslatorEffects struct{
    self *sourceSelectedExpressionTranslatorEffects
    leaf *sourceExpressionTranslationLeafEffects;domain *sourceExpressionDomainAppEffects;equals *sourceEqualsEffects;quantification *sourceExpressionQuantificationEffects
}
func(w *sourceSelectedExpressionTranslatorEffects)known()bool{
    return w!=nil&&w.self==w&&w.leaf.known()&&w.domain.known()&&w.equals.known()&&
        w.leaf.ids==w.domain.ids&&w.leaf.bools==w.equals.bools&&w.domain.functions==w.equals.keys.factories&&(w.quantification==nil||w.quantification.known(w))
}
func sourceSelectedExpressionTranslateFactory(owner *DefaultDomainsTranslator,toSort func(silver.Type)(Sort,bool),w *sourceSelectedExpressionTranslatorEffects)(func(silver.Exp)(Term,bool),bool){
    if !sourceDomainsTranslatorKnown(owner)||!w.known()||owner.sourceDomainsTranslator.effects.selected!=w||toSort==nil{return nil,false}
    return func(e silver.Exp)(Term,bool){return sourceSelectedExpressionTranslate(owner,toSort,e,w)},true
}
func sourceSelectedExpressionTranslate(owner *DefaultDomainsTranslator,toSort func(silver.Type)(Sort,bool),e silver.Exp,w *sourceSelectedExpressionTranslatorEffects)(Term,bool){
    if !sourceDomainsTranslatorKnown(owner)||!w.known()||owner.sourceDomainsTranslator.effects.selected!=w||toSort==nil||e==nil{return nil,false}
    // Actual eta-expanded recursive f for every invocation before
    // original exp match. No native fallback for unqualified cases.
    f:=func(child silver.Exp)(Term,bool){return sourceSelectedExpressionTranslate(owner,toSort,child,w)}
    switch x:=e.(type){
    case *silver.Forall:if w.quantification==nil{return nil,false};return sourceTranslateSelectedForall(owner,x,toSort,f,w)
    case *silver.TrueLit,*silver.FalseLit,*silver.LocalVar,*silver.Result:return sourceTranslateSelectedLeaf(e,toSort,w.leaf)
    case *silver.EqCmp:
        left,right,k:=silver.ScopedSourceSiliconEqCmpFields(x);if !k{return nil,false}
        module,k:=sourceEqualsModule(w.equals);if !k{return nil,false}
        l,k:=f(left);if !k{return nil,false};r,k:=f(right);if !k{return nil,false}
        return sourceEqualsApplyApps(module,l,r,w.equals)
    case *silver.DomainFuncApp:return sourceTranslateSelectedDomainApp(owner,x,toSort,f,w.domain)
    }
    return nil,false
}
