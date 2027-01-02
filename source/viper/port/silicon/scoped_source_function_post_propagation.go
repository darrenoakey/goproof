// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala374–385 original selected positive postcondition
// propagation, two complete strict maps and same retained Lazy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceFunctionPostPropagationWitness struct{
 self *sourceFunctionPostPropagationWitness
 post *sourceFunctionPostAxiomWitness
 transform *sourceFunctionPreconditionEffects
}
func(w *sourceFunctionPostPropagationWitness)known(data *FunctionData)bool{return w!=nil&&w.self==w&&w.post.known(data)&&w.transform.known()&&w.transform.quantification==w.post.quantification&&w.transform.and==w.post.and}
func sourceFunctionDataPostPropagation(data *FunctionData,w *sourceFunctionPostPropagationWitness)(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]
 if !w.known(data){return no,false}
 raw,k:=data.postPreconditionPropagationAxiomWithInfo.GetQualified(func()(any,bool){
  p:=data.sourceFunctionPrefix;pre:=p.applications.precondition
  posts,k:=silver.ScopedSourceSiliconFunctionContractList(data.programFunction,true);if !k{return nil,false};if posts.IsEmpty(){if !w.post.seqModule()||!w.post.seqVarargs(){return nil,false};return sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair](),true}
  keys,k:=sourceFunctionBindingKeys(w.post.and.authority.terms);if !k{return nil,false}
  bindings,k:=sourceFunctionPostBindings(data,w.post,keys);if !k{return nil,false}
  translated,k:=sourceFunctionTranslatedPostsWithInfo(data,w.post.translated);if !k{return nil,false}
  q:=w.post.quantification
  // Original complete first List.map of (Let(...), postInfo), actual
  // Let receiver before bindings and independent Implies/transform.
  bodies,k:=sourcewriterlist.MapQualified(translated,func(tPost *sourceFunctionsSupporterAxiomPair)(*sourceFunctionsSupporterAxiomPair,bool){
   if !sourceTranslatedPostPairKnown(tPost)||!sourceSelectedFactoryModule(LetObj,q.module.factories){return nil,false}
   impl,k:=sourceImpliesModule(q.module.factories);if !k{return nil,false}
   tr,k:=sourceFunctionPreconditionModule(w.transform);if !k{return nil,false}
   body,k:=sourceFunctionPreconditionTransform(tr,tPost.term,data.program,w.transform);if !k{return nil,false}
   implied,k:=sourceImpliesSelected(impl,pre,body,w.post.and.authority.terms,w.post.and.bools);if !k{return nil,false}
   let,k:=sourceLetApply(LetObj,bindings,implied,q.module.factories,w.post.letAssert);if !k{return nil,false}
   pair:=&sourceFunctionsSupporterAxiomPair{term:let,info:tPost.info};return pair,sourceTranslatedPostPairKnown(pair)
  });if !k{return nil,false}
  // Independent complete second List.map. Original adapt receiver
  // before Forall(args,b._1,Seq(Trigger(limitedApplication))).
  return sourcewriterlist.MapQualified(bodies,func(pair *sourceFunctionsSupporterAxiomPair)(*sourceFunctionsSupporterAxiomPair,bool){
   if !sourceTranslatedPostPairKnown(pair){return nil,false}
   encoding:=p.effects.encoding
   f,k:=sourceForallModule(q.forall);if !k{return nil,false}
   args:=p.arguments.arguments;body:=pair.term
   if !w.post.seqModule()||!sourceTriggerModule(q.transform.trigger){return nil,false}
   trigger,k:=sourceTriggerApplyTerm(p.applications.limited,q.transform.trigger);if !k||!w.post.seqVarargs(){return nil,false}
   axiom,k:=sourceForallApplyTriggers(f,args,body,sourcewriterlist.Literal(trigger),q);if !k{return nil,false}
   adjusted,k:=sourceDefaultFunctionAdaptAxiom(encoding,axiom,data);if !k{return nil,false}
   out:=&sourceFunctionsSupporterAxiomPair{term:adjusted,info:pair.info};return out,sourceFunctionAxiomPairKnown(out)
  })
 },func(v any)bool{l,k:=v.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return k&&l.Known()&&sourcewriterlist.Forall(l,sourceFunctionAxiomPairKnown)})
 if !k{return no,false};l,k:=raw.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return l,k&&l.Known()
}
