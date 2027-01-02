// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala268–290 selected positive simple postcondition,
// disabled dependency analysis and actual typed singleton body bindings.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionPostAxiomWitness struct{
 self *sourceFunctionPostAxiomWitness
 translated *sourceFunctionTranslatedPostsWitness
 nested *sourceFunctionNestedAxiomsWitness
 and *sourceAndListEffects
 quantification *sourceQuantificationEffects
 predef,arrowPredef,mapModule,packageModule,listModule,listVarargs,seqModule,seqVarargs,letAssert func()bool
 arrowAssoc func(*Var)bool
 mapVarargs func(*scala21318treeseqmap.SourceTypedTreeSeqPair[*Var,Term])bool
}
func(w *sourceFunctionPostAxiomWitness)known(data *FunctionData)bool{
 return w!=nil&&w.self==w&&w.translated.known(data)&&w.nested.known()&&w.and.known()&&w.quantification.known()&&w.and.authority.terms.factories==w.quantification.module.factories&&w.nested.terms.keys==w.and.authority.axioms&&w.predef!=nil&&w.arrowPredef!=nil&&w.mapModule!=nil&&w.packageModule!=nil&&w.listModule!=nil&&w.listVarargs!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil&&w.letAssert!=nil&&w.arrowAssoc!=nil&&w.mapVarargs!=nil
}
func sourceFunctionBindingKeys(w *sourceTermKeyEffects)(*scalachamp.Ops[*Var],bool){
 if !w.known(){return nil,false}
 return scalachamp.NewOps(func(v *Var)(uint32,bool){return sourceTermKeyVarHash(v,w)},func(a,b *Var)(bool,bool){return sourceTermKeyEqual(a,b,w)},func(a,b *Var)(bool,bool){return a==b,sourceVarKnown(a)&&sourceVarKnown(b)})
}
func sourceFunctionPostBindings(data *FunctionData,w *sourceFunctionPostAxiomWitness,keys *scalachamp.Ops[*Var])(scala21318treeseqmap.SourceTypedTreeSeqMap[*Var,Term],bool){
 // Original Map receiver before Predef ArrowAssoc source conversion
 // and actual formalResult then independent limitedFunctionApplication.
 return scala21318treeseqmap.NewSourceTypedTreeSeqSingletonLiteral(keys,w.mapModule,func()(*scala21318treeseqmap.SourceTypedTreeSeqPair[*Var,Term],bool){
  if !w.arrowPredef(){return nil,false}
  f:=data.sourceFunctionPrefix;key:=f.formalResult
  if !sourceVarKnown(key)||!w.arrowAssoc(key){return nil,false}
  value:=f.applications.limited
  if !sourceAppKnown(value){return nil,false}
  return &scala21318treeseqmap.SourceTypedTreeSeqPair[*Var,Term]{Key:key,Value:value},true
 },w.mapVarargs)
}
func sourceFunctionPostWrapBody(bindings scala21318treeseqmap.SourceTypedTreeSeqMap[*Var,Term],body Term,keys *scalachamp.Ops[*Var],w *sourceFunctionPostAxiomWitness)(Term,bool){
 // Original wrapBody: Let receiver before package.toMap(bodyBindings)
 // (actual Map.empty ++ retained TreeSeqMap), then body argument.
 factories:=w.quantification.module.factories
 if !sourceSelectedFactoryModule(LetObj,factories)||!w.packageModule()||!w.mapModule(){return nil,false}
 m,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[*Var,Term](keys);if !k{return nil,false}
 m,k=m.ConcatMap(bindings,func(a,b Term)(bool,bool){return sourceTermKeyEqual(a,b,w.and.authority.terms)});if !k{return nil,false}
 return sourceLetApply(LetObj,m,body,factories,w.letAssert)
}
func sourceFunctionDataPostAxiom(data *FunctionData,w *sourceFunctionPostAxiomWitness)(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]
 if !w.known(data){return no,false}
 raw,k:=data.postAxiomWithInfo.GetQualified(func()(any,bool){
  if !w.predef()||!sourceFunctionDataPhaseOneKnown(data){return nil,false}
  posts,k:=silver.ScopedSourceSiliconFunctionContractList(data.programFunction,true);if !k{return nil,false};if posts.IsEmpty(){if !w.seqModule(){return nil,false};return sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair](),true}
  p:=data.sourceFunctionPrefix;pre:=p.applications.precondition
  keys,k:=sourceFunctionBindingKeys(w.and.authority.terms);if !k{return nil,false}
  bindings,k:=sourceFunctionPostBindings(data,w,keys);if !k{return nil,false}
  // Original isAnalysisEnabled retained constructor value; false path.
  if p.analysis.enabled{return nil,false}
  factories:=w.quantification.module.factories
  // Actual outer And receiver before nested definitions and List(...)
  // with independently captured Implies then inner And receiver.
  if !sourceSelectedFactoryModule(AndObj,factories){return nil,false}
  nested,k:=sourceFunctionGenerateNestedEmpty(data,w.nested);if !k||!w.listModule(){return nil,false}
  impl,k:=sourceImpliesModule(factories);if !k||!sourceSelectedFactoryModule(AndObj,factories){return nil,false}
  translated,k:=sourceFunctionTranslatedPosts(data,w.translated);if !k{return nil,false}
  rhs,k:=sourceAndListApply(AndObj,translated,w.and);if !k{return nil,false}
  implication,k:=sourceImpliesSelected(impl,pre,rhs,w.and.authority.terms,w.and.bools);if !k||!w.listVarargs(){return nil,false}
  all,k:=sourceBuiltinOrderedConcatList(nested,sourcewriterlist.Literal(implication));if !k{return nil,false}
  list,k:=sourceBuiltinOrderedToSeq(all,w.seqModule);if !k{return nil,false}
  inner,k:=sourceAndListApply(AndObj,list,w.and);if !k||!w.seqModule(){return nil,false}
  // Original Seq receiver before tuple and adaptAxiom receiver
  // before original Forall receiver/args/wrapBody/Trigger.
  encoding:=p.effects.encoding
  f,k:=sourceForallModule(w.quantification.forall);if !k{return nil,false}
  args:=p.arguments.arguments
  wrapped,k:=sourceFunctionPostWrapBody(bindings,inner,keys,w);if !k||!sourceTriggerModule(w.quantification.transform.trigger){return nil,false}
  trigger,k:=sourceTriggerApplyTerm(p.applications.limited,w.quantification.transform.trigger);if !k{return nil,false}
  axiom,k:=sourceForallApply(f,args,wrapped,trigger,w.quantification);if !k{return nil,false}
  adjusted,k:=sourceDefaultFunctionAdaptAxiom(encoding,axiom,data);if !k{return nil,false}
  info,k:=sourceAnalysisAxiomInfoApply(w.translated.metadata.axiom,func()(*NoopAnalysisInfosT,bool){return sourceFunctionDataDefaultInfo(p)},func()(string,bool){return data.programFunction.Name(),true});if !k{return nil,false}
  pair:=&sourceFunctionsSupporterAxiomPair{term:adjusted,info:info};if !sourceFunctionAxiomPairKnown(pair)||!w.seqVarargs(){return nil,false}
  return sourcewriterlist.Literal(pair),true
 },func(v any)bool{l,k:=v.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return k&&l.Known()&&sourcewriterlist.Forall(l,sourceFunctionAxiomPairKnown)})
 if !k{return no,false};l,k:=raw.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return l,k&&l.Known()
}
