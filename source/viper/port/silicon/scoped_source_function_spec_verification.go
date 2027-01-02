// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit.checkSpecificationWelldefinedness
// selected empty retained List pre/post regions through locally, before
// original advancePhase. Actual nonempty producer/recording held.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourceoption")
type sourceFunctionSpecVerificationWitness struct{
 self *sourceFunctionSpecVerificationWitness
 wrapper *sourceFunctionVerifyWitness
 store *sourceSpecificationStoreWitness
 state *sourceSpecificationStateWitness
 joins *sourceSpecificationAnalysisWitness
 recorded *sourceRecordedPathWitness
 phase *sourcePhase1DataWitness
 locally *sourceExecutionLocallyWitness
 producer *sourceProducerProducesWitness
 positive *sourceFunctionProduceBooleanWitness
 vectorModule,locallyModule,producerModule,utilsModule func()bool
 verifierConfig func()(*Config,bool)
 dependencyEnabled func(*Config)(bool,bool)
 contractError func()(func(silver.Exp)(silver.PartialVerificationError,bool),bool)
 convert func(Term,Sort)(Term,bool)
 fresh func(Decider,Sort,sourceoption.Option[silver.PType])(*Var,bool)
}
func(w *sourceFunctionSpecVerificationWitness)known(x *DefaultFunctionsSupporterT)bool{
 return w!=nil&&w.self==w&&w.wrapper.known(x)&&w.store.known()&&w.state.known()&&w.joins.known(x)&&w.recorded.known()&&w.phase.known()&&w.locally!=nil&&w.producer!=nil&&w.vectorModule!=nil&&w.locallyModule!=nil&&w.producerModule!=nil&&w.utilsModule!=nil&&w.verifierConfig!=nil&&w.dependencyEnabled!=nil&&w.contractError!=nil&&w.convert!=nil&&w.fresh!=nil
}
type sourceFunctionSpecPendingAdvance struct{
 self *sourceFunctionSpecPendingAdvance
 data *FunctionData
 result VerificationResult
 phase1 sourcewritervec.SourceWriterEffectVector[*Phase1Data]
 recorders sourcewritervec.SourceWriterEffectVector[FunctionRecorder]
 advanceStarted bool
}
func sourceFunctionSpecBeforeAdvance(x *DefaultFunctionsSupporterT,s *State,f *silver.Function,w *sourceFunctionSpecVerificationWitness)(*sourceFunctionSpecPendingAdvance,bool){
 if !w.known(x)||!sourceFunctionStateKnown(s)||s.sourceInitialState.args.member.Get()!=f{return nil,false}
 // Original independent comment, logger receiver with deferred string,
 // then actual decider/prover comment receiver and body.
 comment:="----- Well-definedness of specifications -----"
 logger,k:=w.wrapper.logger(x);if !k||logger==nil||!w.wrapper.debug(logger,func()(string,bool){return "\n\n"+comment+"\n",true}){return nil,false}
 p,_,k:=sourceFunctionVerifyProver(x);if !k{return nil,false};p.Comment(func()string{return comment})
 data,k:=sourceFunctionVerifyData(x,f,w.wrapper);if !k{return nil,false}
 pres,k:=silver.ScopedSourceSiliconFunctionContractList(f,false);if !k{return nil,false}
 posts,k:=silver.ScopedSourceSiliconFunctionContractList(f,true);if !k{return nil,false}
 // Technical qualification of actual retained strict full contracts;
 // original Producer recursively consumes their flattened conjuncts.
 if !posts.IsEmpty()&&(w.positive==nil||!sourcewriterlist.Forall(posts,sourceFunctionContractKnown)){return nil,false}
 if !pres.IsEmpty()&&(w.positive==nil||!sourcewriterlist.Forall(pres,sourceFunctionContractKnown)){return nil,false}
 g,k:=sourceSpecificationStore(data,f,w.store);if !k{return nil,false}
 s0,k:=sourceFunctionSpecificationState(x,s,g,w.state);if !k{return nil,false}
 pre,k:=sourceSpecificationJoin(x,true,w.joins);if !k{return nil,false}
 post,k:=sourceSpecificationJoin(x,false,w.joins);if !k{return nil,false}
 if !w.vectorModule(){return nil,false};phase1:=sourcewritervec.EmptySourceVector[*Phase1Data]()
 if !w.vectorModule(){return nil,false};recorders:=sourcewritervec.EmptySourceVector[FunctionRecorder]()
 v,k:=x.verifier.(*DefaultMainVerifierImpl);if !k||!w.locally.known(v)||!w.producer.known(v)||!w.locallyModule(){return nil,false}
 result,k:=sourceExecutionLocally(s0,v,func(s1 *State,_ *DefaultMainVerifierImpl)(VerificationResult,bool){
  d,k:=sourceFunctionVerifyDecider(x);if !k{return nil,false}
  mark,k:=sourceDeciderPathMark(d,w.locally.scopes);if !k{return nil,false}
  // Original producer receiver, s1, toSf(?s) captures actual term.
  var actualProducer *ProducerT
  if w.positive!=nil{
   actualProducer,k=sourceProducerModule(w.positive.module);if !k||!w.positive.known(actualProducer,v){return nil,false}
  }else if !w.producerModule(){return nil,false}
  if !w.utilsModule(){return nil,false}
  predef,k:=sourcePredefModule(x.sourceFunctionsSupporter.witness.predef);if !k{return nil,false};snap:=predef.Qs()
  sf:=&sourceProducerSnapshotFunction{apply:func(sort Sort,unused *DefaultMainVerifierImpl)(Term,bool){return w.convert(snap,sort)}};sf.self=sf
  errorFactory,k:=w.contractError();if !k{return nil,false}
  prepared,k:=sourceProducerPrepare(s1,sf,pres,errorFactory,v,pre,w.producer);if !k{return nil,false}
  continuation:=func(s2 *State,_ *DefaultMainVerifierImpl)(VerificationResult,bool){
   // Original debug false guard retains same s2.
   debug,k:=w.phase.debug();if !k||debug{return nil,false}
   d,k:=sourceFunctionVerifyDecider(x);if !k{return nil,false}
   path,k:=d.Pcs().(*LayeredPathConditionStack);if !k||path!=d.sourceDecider.start.path{return nil,false}
   recorded,k:=sourceRecordedPathAfter(path,mark,w.recorded);if !k{return nil,false}
   nodes:=&sourceRecordedNodeWitness{recorded:recorded,verifierConfig:w.verifierConfig,dependencyEnabled:w.dependencyEnabled};nodes.self=nodes
   before:=phase1;value,k:=sourcePhase1DataNew(s2,recorded,nodes,w.phase);if !k{return nil,false}
   phase1,k=sourcewritervec.AppendOne(before,value);if !k{return nil,false}
   // Original independent producer/freshSnap closure and post error factory.
   if w.positive!=nil{actualProducer,k=sourceProducerModule(w.positive.module);if !k{return nil,false}}else if !w.producerModule(){return nil,false}
   if !w.utilsModule(){return nil,false}
   fresh:=&sourceProducerSnapshotFunction{apply:func(sort Sort,vv *DefaultMainVerifierImpl)(Term,bool){
    d:=vv.Decider();if d==nil{return nil,false}
    c,k:=w.verifierConfig();if !k||c==nil{return nil,false};debug,k:=s0.sourceInitialState.w.debug(c);if !k||debug{return nil,false}
    return w.fresh(d,sort,sourceoption.None[silver.PType]())
   }};fresh.self=fresh
   errorFactory,k:=w.contractError();if !k{return nil,false}
   second,k:=sourceProducerPrepare(s2,fresh,posts,errorFactory,v,post,w.producer);if !k{return nil,false}
   postContinuation:=func(s3 *State,_ *DefaultMainVerifierImpl)(VerificationResult,bool){
    before:=recorders;if !sourceSpecificationStateKnown(s3){return nil,false}
    recorder:=s3.sourceInitialState.functionRecorder;if !sourceActualRecorderKnown(recorder){return nil,false}
    recorders,k=sourcewritervec.AppendOne[FunctionRecorder](before,recorder);if !k||!w.locally.successModule(){return nil,false}
    success,k:=sourceNewSiliconSuccess();return success,k
   }
   if w.positive!=nil{return sourceFunctionProducerTlcsSelected(actualProducer,second,postContinuation,w.positive)}
   return sourceProducerTlcsEmpty(second,postContinuation)
  }
  if w.positive!=nil{return sourceFunctionProducerTlcsSelected(actualProducer,prepared,continuation,w.positive)}
  return sourceProducerTlcsEmpty(prepared,continuation)
 },w.locally);if !k{return nil,false}
 // Source technical boundary: original data.advancePhase(recorders)
 // executes in sourceFunctionSpecComplete. Do not return
 // this as completed specification verification before that operation.
 r:=&sourceFunctionSpecPendingAdvance{data:data,result:result,phase1:phase1,recorders:recorders};r.self=r
 return r,true
}

