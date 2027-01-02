// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// HeapAccessReplacingExpressionTranslator.scala43–63/91–95/151
// original selected phase2 simple body, actual retained context.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceHeapTranslateBodyWitness struct{
 self *sourceHeapTranslateBodyWitness
 translator *HeapAccessReplacingExpressionTranslator
 leaf *sourceExpressionTranslationLeafEffects
 equals *sourceEqualsEffects
 eqExtractor func(*silver.EqCmp)bool
 // Actual eta receiver/function formation, independent each occurrence.
 eta func(*DefaultSymbolConverterImpl)(func(silver.Type)(Sort,bool),bool)
}
func(w *sourceHeapTranslateBodyWitness)known(x *HeapAccessReplacingExpressionTranslator)bool{return w!=nil&&w.self==w&&w.translator==x&&sourceHeapTranslatorKnown(x)&&w.leaf.known()&&w.eta!=nil}
func sourceHeapTranslateBody(x *HeapAccessReplacingExpressionTranslator,p *silver.Program,f *silver.Function,data *FunctionData,w *sourceHeapTranslateBodyWitness)(sourceoption.Option[Term],bool){
 var no sourceoption.Option[Term]
 if !w.known(x)||!sourceFunctionDataPhaseTwoKnown(data)||data.expressionTranslatorField!=x||data.program!=p||data.programFunction!=f{return no,false}
 o:=x.sourceHeapTranslator
 // Original public translate assignments exactly func/program/data/failed.
 x.func_=f;o.function=f
 x.program=p;o.program=p
 x.data=data;o.data=data
 x.failed=false;o.bodyTranslated=true;o.postTranslated=false
 // Actual func.body Option.map; no callback on empty. Selected defined
 // ordinary simple body before independently formed private eta.
 body,k:=silver.ScopedSourceSiliconFunctionBody(f);if !k||!body.Known(){return no,false}
 if body.IsEmpty(){return sourceoption.None[Term](),sourceHeapTranslatorKnown(x)}
 exp:=body.Get();if !sourceEvaluatorSimpleExpressionKnown(exp){return no,false}
 toSort,k:=w.eta(o.converter);if !k||toSort==nil{return no,false}
 var term Term
 // Original overriding AbstractLocalVar case actual formalArgs.get.
 // Selected successful Some returns retained original Var unchanged.
 if local,isLocal:=exp.(*silver.LocalVar);isLocal{
  entry,k:=data.sourceFunctionPrefix.formalArgs.Get(local);if !k||entry.IsEmpty(){return no,false}
  term=entry.Get();if !sourceSelectedTermKnown(term){return no,false}
 }else{
  // Original super.translate(symbolConverter.toSort)(e), independent
  // second eta, not reuse of incoming toSort.
  lower,k:=w.eta(o.converter);if !k||lower==nil{return no,false}
  term,k=sourceTranslateSelectedLeaf(exp,lower,w.leaf);if !k{return no,false}
 }
 result:=sourceoption.Some(term)
 // Original failed check after complete Option.map.
 if x.failed{return sourceoption.None[Term](),true}
 return result,sourceHeapTranslatorKnown(x)
}
func sourceFunctionDataOptBody(data *FunctionData,w *sourceHeapTranslateBodyWitness,predef func()bool)(sourceoption.Option[Term],bool){
 var no sourceoption.Option[Term]
 if !sourceFunctionDataPhaseTwoKnown(data)||predef==nil||!w.known(data.expressionTranslatorField){return no,false}
 raw,k:=data.optBody.GetQualified(func()(any,bool){
  if !predef(){return nil,false}
  // Original phase==2 assertion before actual translator receiver
  // followed by original program, programFunction, this.
  t:=data.expressionTranslatorField
  return sourceHeapTranslateBody(t,data.program,data.programFunction,data,w)
 },func(v any)bool{o,k:=v.(sourceoption.Option[Term]);return k&&o.Known()&&(o.IsEmpty()||sourceSelectedTermKnown(o.Get()))})
 if !k{return no,false};o,k:=raw.(sourceoption.Option[Term]);return o,k&&o.Known()
}
