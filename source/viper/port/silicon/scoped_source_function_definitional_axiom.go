// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala334–356 original selected simple definitional axiom
// after completed phase2, same actual optBody and axiom Lazy owners.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceFunctionDefinitionalWitness struct{
 self *sourceFunctionDefinitionalWitness
 translate *sourceHeapTranslateBodyWitness
 nested *sourceFunctionNestedAxiomsWitness
 predicates *sourceFunctionPredicateTriggersWitness
 and *sourceAndVarargsEffects
 quantification *sourceQuantificationEffects
 predef,optionPredef,annotationClassTag,listModule,listVarargs,seqModule,seqVarargs func()bool
 wrapOne func(Term)bool
}
func(w *sourceFunctionDefinitionalWitness)known(data *FunctionData)bool{
 return w!=nil&&w.self==w&&sourceFunctionDataPhaseTwoKnown(data)&&w.translate.known(data.expressionTranslatorField)&&w.nested.known()&&w.predicates.known()&&w.and.known()&&w.quantification.known()&&w.and.list.authority.terms.factories==w.quantification.module.factories&&w.nested.terms.keys==w.and.list.authority.axioms&&w.predef!=nil&&w.optionPredef!=nil&&w.annotationClassTag!=nil&&w.listModule!=nil&&w.listVarargs!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil&&w.wrapOne!=nil
}
func sourceFunctionDataDefinitional(data *FunctionData,w *sourceFunctionDefinitionalWitness)(sourceoption.Option[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourceoption.Option[*sourceFunctionsSupporterAxiomPair]
 if !w.known(data){return no,false}
 raw,k:=data.definitionalAxiomWithInfo.GetQualified(func()(any,bool){
  if !w.predef(){return nil,false}
  translated,k:=sourceFunctionDataOptBody(data,w.translate,w.optionPredef);if !k{return nil,false}
  if translated.IsEmpty(){return sourceoption.None[*sourceFunctionsSupporterAxiomPair](),true}
  translatedBody:=translated.Get();p:=data.sourceFunctionPrefix
  pre:=p.applications.precondition
  nested,k:=sourceFunctionGenerateNestedEmpty(data,w.nested);if !k{return nil,false}
  factories:=w.quantification.module.factories
  // Actual outer And receiver before retained nested ++ List(...).
  // Independent List and Implies receivers before nested And and
  // direct BuiltinEquals(functionApplication, translatedBody).
  if !sourceSelectedFactoryModule(AndObj,factories)||!w.listModule(){return nil,false}
  impl,k:=sourceImpliesModule(factories);if !k{return nil,false}
  if !sourceSelectedFactoryModule(AndObj,factories)||!sourceSelectedFactoryModule(BuiltinEqualsObj,factories){return nil,false}
  eq,k:=sourceBuiltinEqualsApply(BuiltinEqualsObj,p.applications.function,translatedBody,factories,w.quantification.sorts);if !k{return nil,false}
  rhs,k:=sourceAndApplyOne(AndObj,eq,w.wrapOne,w.and);if !k{return nil,false}
  implication,k:=sourceImpliesSelected(impl,pre,rhs,w.and.list.authority.terms,w.and.list.bools);if !k||!w.listVarargs(){return nil,false}
  all,k:=sourceBuiltinOrderedConcatList(nested,sourcewriterlist.Literal(implication));if !k{return nil,false}
  list,k:=sourceBuiltinOrderedToSeq(all,w.seqModule);if !k{return nil,false}
  body,k:=sourceAndListApply(AndObj,list,w.and.list);if !k{return nil,false}
  // Original getUniqueInfo[AnnotationInfo], selected None or opaque
  // absent known annotation, and actual predicateTrigger values.toSeq.
  ann,k:=silver.ScopedSourceInitialAnnotationInfo(data.programFunction.Info(),w.annotationClassTag);if !k{return nil,false}
  opaque:=false
  if ann.IsDefined(){opaque,k=ann.Get().ScopedSourceMap1Contains("opaque");if !k{return nil,false}}
  var actual sourcewriterlist.List[*App]
  if opaque{
   if !w.seqModule()||!w.seqVarargs(){return nil,false};actual=sourcewriterlist.Nil[*App]()
  }else{
   triggers,k:=sourceFunctionPredicateTriggers(data,w.predicates);if !k{return nil,false}
   size,k:=triggers.Size();if !k||size!=0||!w.seqModule(){return nil,false}
   // Actual values.toSeq knownSize0 -> Nil (selected empty).
   actual=sourcewriterlist.Nil[*App]()
  }
  // Original outer adaptAxiom receiver before independent inner
  // definitionalAxiom receiver and arguments, then bodyAnalysisInfo.
  encoding:=p.effects.encoding
  q,k:=sourceDefaultFunctionDefinitional(p.effects.encoding,data,body,actual,w.quantification);if !k{return nil,false}
  q,k=sourceDefaultFunctionAdaptAxiom(encoding,q,data);if !k||!sourceAnalysisAxiomInfoKnown(p.metadata.body){return nil,false}
  pair:=&sourceFunctionsSupporterAxiomPair{term:q,info:p.metadata.body}
  return sourceoption.Some(pair),sourceFunctionAxiomPairKnown(pair)
 },func(v any)bool{o,k:=v.(sourceoption.Option[*sourceFunctionsSupporterAxiomPair]);return k&&o.Known()&&(o.IsEmpty()||sourceFunctionAxiomPairKnown(o.Get()))})
 if !k{return no,false};o,k:=raw.(sourceoption.Option[*sourceFunctionsSupporterAxiomPair]);return o,k&&o.Known()
}
