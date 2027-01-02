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
  // Original Result case precedes AbstractLocalVar and returns the
  // retained data.formalResult, without formalArgs lookup or super eta.
  if _,isResult:=inhaling.(*silver.Result);isResult{
   v:=data.sourceFunctionPrefix.formalResult;return v,sourceVarKnown(v)
  }
  if local,isLocal:=inhaling.(*silver.LocalVar);isLocal{
   entry,k:=data.sourceFunctionPrefix.formalArgs.Get(local);if !k||entry.IsEmpty(){return nil,false}
   v:=entry.Get();return v,sourceVarKnown(v)
  }
  // Original super.translate(symbolConverter.toSort)(e) independent
  // eta and actual retained leaf term conversion.
  lower,k:=w.eta(o.converter);if !k||lower==nil{return nil,false}
  return sourceTranslateSelectedLeaf(inhaling,lower,w.leaf)
 })
}

func sourceFunctionPostTranslateKnown(e silver.Exp)bool{
 return sourceFunctionProduceSimpleKnown(e)||silver.ScopedSourceSiliconBooleanResultKnown(e)
}
