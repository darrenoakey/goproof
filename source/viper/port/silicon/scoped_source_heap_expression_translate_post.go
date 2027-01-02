// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original HeapAccessReplacingExpressionTranslator.scala62–80/91–95
// selected simple postcondition strict actual List.map.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
func sourceHeapTranslatePostcondition(x *HeapAccessReplacingExpressionTranslator,p *silver.Program,posts sourcewriterlist.List[silver.Exp],data *FunctionData,w *sourceHeapTranslateBodyWitness)(sourcewriterlist.List[Term],bool){
 var no sourcewriterlist.List[Term]
 if !w.known(x)||!sourceFunctionDataPhaseOneKnown(data)||data.program!=p||data.expressionTranslatorField!=x||!posts.Known()||!sourcewriterlist.Forall(posts,sourceFunctionPostTranslateKnown){return no,false}
 o:=x.sourceHeapTranslator
 // Original own program/data/failed assignments; func stays the
 // previous actual value, not replaced by current data's function.
 x.program=p;o.program=p
 x.data=data;o.data=data
 x.failed=false;o.postTranslated=true;o.bodyTranslated=false
 // Original posts.map, eta receiver before independently p.whenInhaling.
 return sourcewriterlist.MapQualified(posts,func(exp silver.Exp)(Term,bool){
  toSort,k:=w.eta(o.converter);if !k||toSort==nil{return nil,false}
  inhaling,k:=silver.ScopedSourceProducerWhenInhaling(exp);if !k||!sourceFunctionPostTranslateKnown(inhaling){return nil,false}
  return sourceHeapTranslateSelectedExpr(x,inhaling,toSort,data,w,true)
 })
}

func sourceFunctionPostTranslateKnown(e silver.Exp)bool{
 return sourceFunctionContractKnown(e)
}

// Original virtual protected translate: fixed retained Result and
// AbstractLocalVar branches precede super.translate. The inherited
// recursive f dispatches back to this original concrete override.
func sourceHeapTranslateSelectedExpr(x *HeapAccessReplacingExpressionTranslator,e silver.Exp,toSort func(silver.Type)(Sort,bool),data *FunctionData,w *sourceHeapTranslateBodyWitness,post bool)(Term,bool){
 if !w.known(x)||x.sourceHeapTranslator.data!=data||toSort==nil{return nil,false}
 if post{if !sourceFunctionDataPhaseOneKnown(data)||!sourceFunctionPostTranslateKnown(e){return nil,false}}else if !sourceFunctionDataPhaseTwoKnown(data)||!sourceFunctionBodyExpressionKnown(e){return nil,false}
 if _,isResult:=e.(*silver.Result);isResult{v:=data.sourceFunctionPrefix.formalResult;return v,sourceVarKnown(v)}
 if local,isLocal:=e.(*silver.LocalVar);isLocal{
  entry,k:=data.sourceFunctionPrefix.formalArgs.Get(local);if !k||entry.IsEmpty(){return nil,false};v:=entry.Get();return v,sourceVarKnown(v)
 }
 // Original independent super.translate(symbolConverter.toSort)(e).
 lower,k:=w.eta(x.sourceHeapTranslator.converter);if !k||lower==nil{return nil,false}
 // Original ExpressionTranslator val f = translate(toSort) _; virtual
 // dispatch through same retained converter function argument.
 f:=func(child silver.Exp)(Term,bool){return sourceHeapTranslateSelectedExpr(x,child,lower,data,w,post)}
 if cmp,isEq:=e.(*silver.EqCmp);isEq{
  if !w.equals.known()||w.equals.bools!=w.leaf.bools||w.eqExtractor==nil||!w.eqExtractor(cmp){return nil,false}
  l,r,k:=silver.ScopedSourceSiliconEqCmpFields(cmp);if !k{return nil,false}
  module,k:=sourceEqualsModule(w.equals);if !k{return nil,false}
  left,k:=f(l);if !k{return nil,false};right,k:=f(r);if !k{return nil,false}
  a,ak:=left.(*Var);b,bk:=right.(*Var);if !ak||!bk{return nil,false}
  return sourceEqualsApplyVars(module,a,b,w.equals)
 }
 return sourceTranslateSelectedLeaf(e,lower,w.leaf)
}
