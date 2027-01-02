// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala291–319 selected empty precondition
// replay and actual simple body evaluation/postcondition consume.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceFunctionBodyLocallyWitness struct{
 self *sourceFunctionBodyLocallyWitness
 prefix *sourceFunctionBodyPrefixWitness
 local *sourceExecutionLocallyWitness
 and *sourceAndListEffects
 bigAnd *sourceProducerBigAndWitness
 branch *sourceDeciderBranchWitness
 eval *sourceFunctionEvalWitness
 consume *sourceFunctionConsumeEmptyWitness
 consumePositive *sourceFunctionConsumeSelectedWitness
 factories *sourceSelectedFactoryWitness
 keys *sourceEqualsEffects
 config func()(*Config,bool)
 locallyModule,astBigAndReceiver,optionModule,definitionDefault func()bool
 errorsModule,partialModule,anonymousClass func()bool
 partialApply func(*silver.Function,silver.ErrorReason)(silver.VerificationError,bool)
}
func(w *sourceFunctionBodyLocallyWitness)known(o *sourceFunctionBodyPrefix,v *DefaultMainVerifierImpl)bool{
 return w!=nil&&w.self==w&&o.known()&&w.prefix==o.w&&w.local.known(v)&&w.and.known()&&w.bigAnd.known()&&w.branch!=nil&&w.eval!=nil&&w.consume!=nil&&w.factories.known()&&w.keys.known()&&w.keys.keys.factories==w.factories&&w.and.authority.terms==w.keys.keys&&w.eval.bools==w.keys.bools&&w.config!=nil&&w.locallyModule!=nil&&w.astBigAndReceiver!=nil&&w.optionModule!=nil&&w.definitionDefault!=nil&&w.errorsModule!=nil&&w.partialModule!=nil&&w.anonymousClass!=nil&&w.partialApply!=nil
}
func sourceFunctionBodyDebug(w *sourceFunctionBodyLocallyWitness)(bool,bool){x,k:=sourceEvaluatorModule(w.eval.module);if !k{return false,false};return sourceEvaluatorDebug(x,w.eval.module)}
func sourceFunctionBodyLocalBlock(o *sourceFunctionBodyPrefix,phase *sourcePhase1DataOwner,s *State,v *DefaultMainVerifierImpl,w *sourceFunctionBodyLocallyWitness)(VerificationResult,bool){
 if !w.known(o,v)||phase==nil||!sourceSpecificationStateKnown(s)||phase.sPre!=s||!phase.bcsPre.IsEmpty()||!phase.bcsPreExp.IsEmpty(){return nil,false}
 // Original terms.And receiver before complete labelled branch List.map.
 if !sourceSelectedFactoryModule(AndObj,w.factories){return nil,false}
 bcs,k:=sourcewriterlist.MapQualified(phase.bcsPre,func(*sourcePathAssumptionNode)(Term,bool){return nil,false});if !k{return nil,false}
 labelled,k:=sourceAndListApply(AndObj,bcs,w.and);if !k{return nil,false}
 d,k:=sourceFunctionVerifyDecider(o.supporter);if !k||d!=v.sourceBase.decider||!w.branch.known(d)||!w.astBigAndReceiver(){return nil,false}
 exps,k:=sourcewriterlist.MapQualified(phase.bcsPreExp,func(p *sourcePathBranchExp)(silver.Exp,bool){if p==nil{return nil,false};return p.exp,true});if !k{return nil,false}
 expr,k:=sourceProducerBigAnd(exps,w.bigAnd);if !k||!w.optionModule(){return nil,false}
 debug,k:=sourceFunctionBodyDebug(w);if !k||debug{return nil,false}
 pair:=&sourcePathBranchExp{exp:expr,old:sourceoption.None[silver.Exp]()}
 if !sourceDeciderSetBranchSelected(d,labelled,pair,o.pre,w.branch){return nil,false}
 // Independent labelled PCS strict List.map, then actual decider
 // before Option.when(debugOn) and explicit enforceAssumption=false.
 pcs,k:=sourcewriterlist.MapQualified(phase.pcsPre,func(pair *sourcePathAssumptionNode)(Term,bool){
  if pair==nil{return nil,false}
  d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider{return nil,false}
  h,k:=sourceDefaultDeciderAnalysisHooks(d,w.eval.hooks);if !k{return nil,false}
  return sourceNoAnalysisWithLabel(h,pair.assumption,pair.nodeID,w.eval.hooks)
 });if !k{return nil,false}
 d,k=sourceFunctionVerifyDecider(o.supporter);if !k||d!=v.sourceBase.decider||!w.optionModule(){return nil,false}
 debug,k=sourceFunctionBodyDebug(w);if !k||debug||!sourceDeciderAssumeList(d,pcs,sourceoption.None[DebugExp](),o.pre,w.branch,w.definitionDefault){return nil,false}
 // Original actual v.decider.prover receiver before independent Config
 // and retained saturation timeout afterContract.
 d,k=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider{return nil,false}
 p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||p!=d.sourceDecider.prover{return nil,false}
 cfg,k:=w.config();if !k||cfg!=v.sourceBase.config||cfg.sourceSaturation==nil{return nil,false}
 t,k:=sourceConfigSaturationModule(cfg,cfg.sourceSaturation);if !k||!sourceConfigSaturationModuleKnown(t,cfg,cfg.sourceSaturation)||!sourceZ3BoundSaturate(p,t.sourceTimeouts.values[1]){return nil,false}
 debug,k=sourceFunctionBodyDebug(w);if !k||debug{return nil,false}
 // Actual evaluator singleton before FunctionNotWellformed partial.
 evaluator,k:=sourceEvaluatorModule(w.eval.module);if !k{return nil,false}
 errorValue,k:=silver.ScopedSourceNewFunctionNotWellformedPartial(o.function,w.errorsModule,w.partialModule,w.anonymousClass,w.partialApply);if !k{return nil,false}
 return sourceFunctionEvalSimple(evaluator,s,o.body,errorValue,v,o.bodyInfo,func(s2 *State,term Term,newExp sourceoption.Option[silver.Exp],v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  if v1!=v||!newExp.Known(){return nil,false}
  debug,k:=sourceFunctionBodyDebug(w);if !k||debug{return nil,false}
  debugExp:=sourceoption.None[DebugExp]()
  d,k:=sourceFunctionVerifyDecider(o.supporter);if !k||d!=v.sourceBase.decider||!sourceSelectedFactoryModule(BuiltinEqualsObj,w.factories){return nil,false}
  result:=o.data.sourceFunctionPrefix.formalResult
  var equality Term
  if other,varCase:=term.(*Var);varCase{equality,k=sourceBuiltinEqualsApplyVars(BuiltinEqualsObj,result,other,w.keys)}else{equality,k=sourceBuiltinEqualsApply(BuiltinEqualsObj,result,term,w.factories,w.keys.bools.sorts)}
  if !k||!sourceDeciderAssumeDebugNone(d,equality,debugExp,o.bodyInfo,w.branch.assume){return nil,false}
  debug,k=sourceFunctionBodyDebug(w);if !k||debug{return nil,false}
  consumer,k:=sourceConsumerModule(w.consume.module);if !k{return nil,false}
  postContinuation:=func(s3 *State,_ sourceoption.Option[Term],_ *DefaultMainVerifierImpl)(VerificationResult,bool){
   before:=o.recorders;recorder:=s3.sourceInitialState.functionRecorder
   if !sourceActualRecorderKnown(recorder){return nil,false}
   o.recorders,k=sourcewritervec.AppendOne[FunctionRecorder](before,recorder);if !k||!w.local.successModule(){return nil,false}
   r,k:=sourceNewSiliconSuccess();return r,k
  }
  if w.consumePositive!=nil{if w.consumePositive.empty!=w.consume{return nil,false};return sourceFunctionConsumesSelected(consumer,s2,o.posts,o.postError,v,o.post,postContinuation,w.consumePositive)}
  return sourceFunctionConsumesEmpty(consumer,s2,o.posts,o.postError,v,o.post,postContinuation,w.consume)
 },w.eval)
}
