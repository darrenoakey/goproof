// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala361–373 original selected body precondition
// propagation, same actual optBody and source Lazy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceFunctionBodyPropagationWitness struct{
 self *sourceFunctionBodyPropagationWitness
 define *sourceFunctionDefinitionalWitness
 transform *sourceFunctionPreconditionEffects
}
func(w *sourceFunctionBodyPropagationWitness)known(data *FunctionData)bool{return w!=nil&&w.self==w&&w.define.known(data)&&w.transform.known()&&w.transform.quantification==w.define.quantification&&w.transform.and==w.define.and.list}
func sourceFunctionDataBodyPropagation(data *FunctionData,w *sourceFunctionBodyPropagationWitness)(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]
 if !w.known(data){return no,false}
 raw,k:=data.bodyPreconditionPropagationAxiomWithInfo.GetQualified(func()(any,bool){
  p:=data.sourceFunctionPrefix
  pre:=p.applications.precondition
  body,k:=silver.ScopedSourceSiliconFunctionBody(data.programFunction);if !k{return nil,false}
  bodyPreconditions:=sourceoption.None[*sourceFunctionsSupporterAxiomPair]()
  if body.IsDefined(){
   translated,k:=sourceFunctionDataOptBody(data,w.define.translate,w.define.optionPredef);if !k{return nil,false}
   if translated.IsDefined(){
    translatedBody:=translated.Get()
    // Actual Implies receiver before FunctionPreconditionTransformer,
    // same original translated term and program.
    q:=w.define.quantification
    impl,k:=sourceImpliesModule(q.module.factories);if !k{return nil,false}
    transform,k:=sourceFunctionPreconditionModule(w.transform);if !k{return nil,false}
    condition,k:=sourceFunctionPreconditionTransform(transform,translatedBody,data.program,w.transform);if !k{return nil,false}
    actual,k:=sourceImpliesSelected(impl,pre,condition,w.define.and.list.authority.terms,w.define.and.list.bools);if !k{return nil,false}
    // Original adaptAxiom receiver before independent Forall receiver,
    // data.arguments, body and Seq(Trigger(functionApplication)).
    encoding:=p.effects.encoding
    f,k:=sourceForallModule(q.forall);if !k{return nil,false}
    args:=p.arguments.arguments
    if !w.define.seqModule()||!sourceTriggerModule(q.transform.trigger){return nil,false}
    trigger,k:=sourceTriggerApplyTerm(p.applications.function,q.transform.trigger);if !k||!w.define.seqVarargs(){return nil,false}
    ts:=sourcewriterlist.Literal(trigger)
    term,k:=sourceForallApplyTriggers(f,args,actual,ts,q);if !k{return nil,false}
    adapted,k:=sourceDefaultFunctionAdaptAxiom(encoding,term,data);if !k||!sourceAnalysisAxiomInfoKnown(p.metadata.body){return nil,false}
    pair:=&sourceFunctionsSupporterAxiomPair{term:adapted,info:p.metadata.body};if !sourceFunctionAxiomPairKnown(pair){return nil,false}
    bodyPreconditions=sourceoption.Some(pair)
   }
  }
  // Original Option.toSeq implicit Option.option2Iterable? Scala
  // Option overrides toList, then original List retained as Seq.
  if bodyPreconditions.IsEmpty(){return sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair](),true}
  return sourcewriterlist.Cons(bodyPreconditions.Get(),sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair]()),true
 },func(v any)bool{l,k:=v.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return k&&l.Known()&&sourcewriterlist.Forall(l,sourceFunctionAxiomPairKnown)})
 if !k{return no,false};l,k:=raw.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return l,k&&l.Known()
}
