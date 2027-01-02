// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// MethodSupporter.scala104–145 actual selected empty pre/post and
// empty straight-line CFG normal execution, retained physical effects.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMethodNestedExecutionWitness struct{
 self *sourceMethodNestedExecutionWitness
 pre *sourceMethodPreExecutionWitness
 locally *sourceWorkerExecutionLocallyWitness
 producer *sourceWorkerProducesWitness
 positiveProducer *sourceWorkerProduceBooleanWitness
 consumer *sourceWorkerConsumesWitness
 positiveConsumer *sourceWorkerConsumeBooleanWitness
 executor *sourceExecutorEmptyGraphWitness
 states *sourceMethodNestedStateWitness
 locallyModule,producerModule,consumerModule,utilsModule,wellformedClass func()bool
 contractError func()(func(silver.Exp)(silver.PartialVerificationError,bool),bool)
 config func()(*Config,bool)
 configDebug func(*Config)(bool,bool)
 fresh func(Decider,Sort,sourceoption.Option[silver.PType])(*Var,bool)
 log func(*WorkerVerifierImpl)(MemberSymbExLogger,bool)
 openScope func(MemberSymbExLogger,*WellformednessCheckRecord)(int32,bool)
 closeScope func(MemberSymbExLogger,int32)bool
 debugLabel func(*WorkerVerifierImpl,*State)(sourceoption.Option[string],bool)
 debug func(*WorkerVerifierImpl)(bool,bool)
 closeMember func(MemberSymbExLogger)bool
 seqModule func()bool
 singletonResult func(VerificationResult)bool
}
func(w *sourceMethodNestedExecutionWitness)known(v *WorkerVerifierImpl)bool{
 return w!=nil&&w.self==w&&w.pre!=nil&&w.locally.known(v)&&w.producer.known(v)&&w.consumer.known(v)&&w.executor!=nil&&w.states.known()&&w.locallyModule!=nil&&((w.producerModule!=nil&&w.positiveProducer==nil)||(w.producerModule==nil&&w.positiveProducer!=nil&&w.positiveProducer.module!=nil&&w.states.actualProducer==w.positiveProducer.module&&w.pre.state.actualProducer==w.positiveProducer.module))&&((w.consumerModule!=nil&&w.positiveConsumer==nil)||(w.consumerModule==nil&&w.positiveConsumer!=nil&&w.positiveConsumer.module!=nil))&&w.utilsModule!=nil&&w.wellformedClass!=nil&&w.contractError!=nil&&w.config!=nil&&w.configDebug!=nil&&w.fresh!=nil&&w.log!=nil&&w.openScope!=nil&&w.closeScope!=nil&&w.debugLabel!=nil&&((w.positiveProducer==nil&&w.debug!=nil)||(w.positiveProducer!=nil&&w.debug==nil))&&w.closeMember!=nil&&w.seqModule!=nil&&w.singletonResult!=nil
}
func sourceMethodNestedLog(v *WorkerVerifierImpl,w *sourceMethodNestedExecutionWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false}
 return l,l==v.sourceBase.symbEx.Get()
}
func sourceMethodNestedFresh(w *sourceMethodNestedExecutionWitness)(*sourceWorkerProducerSnapshotFunction,bool){
 if !w.utilsModule(){return nil,false}
 sf:=&sourceWorkerProducerSnapshotFunction{apply:func(sort Sort,v *WorkerVerifierImpl)(Term,bool){
  d:=v.Decider();if d==nil{return nil,false}
  cfg,k:=w.config();if !k||cfg!=v.sourceBase.config{return nil,false}
  debug,k:=w.configDebug(cfg);if !k||debug{return nil,false}
  return w.fresh(d,sort,sourceoption.None[silver.PType]())
 }};sf.self=sf
 return sf,true
}
func sourceMethodNestedExecution(o *sourceMethodPreExecutionOwner,w *sourceMethodNestedExecutionWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if w==nil||o==nil||o.self!=o||o.w!=w.pre||!sourceMethodVerifyStateKnown(o.state)||!sourcePathStackKnown(o.emptyPCS){return no,false}
 s:=o.state;args:=s.sourceInitialState.methodVerify.args;prefix:=args.prefix
 v,k:=prefix.w.supporter.verifier.(*WorkerVerifierImpl);if !k||!w.known(v){return no,false}
 pres,posts:=prefix.pres,prefix.posts;if !sourceWorkerContractKnown(pres)||!sourceWorkerContractKnown(posts){return no,false}
 if !w.locallyModule(){return no,false}
 result,k:=sourceWorkerExecutionLocally(s,v,func(s1 *State,v1 *WorkerVerifierImpl)(VerificationResult,bool){
  producer,k:=sourceMethodProducerDemand(w);if !k{return nil,false}
  sf,k:=sourceMethodNestedFresh(w);if !k{return nil,false}
  errorFactory,k:=w.contractError();if !k{return nil,false}
  prepared,k:=sourceWorkerProducerPrepare(s1,sf,pres,errorFactory,v1,o.pre,w.producer);if !k{return nil,false}
  return sourceMethodProducerTlcs(producer,prepared,func(s2 *State,v2 *WorkerVerifierImpl)(VerificationResult,bool){
   // Actual v2.decider.prover before independent current config and
   // retained saturation timeout module/afterContract option.
   d,k:=v2.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
   p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||p!=d.sourceDecider.prover{return nil,false}
   cfg,k:=w.config();if !k||cfg!=v2.sourceBase.config||cfg.sourceSaturation==nil{return nil,false}
   t,k:=sourceConfigSaturationModule(cfg,cfg.sourceSaturation);if !k||!sourceConfigSaturationModuleKnown(t,cfg,cfg.sourceSaturation)||!sourceZ3BoundSaturate(p,t.sourceTimeouts.values[1]){return nil,false}
   s2b,k:=sourceMethodPreHeapCopy(s2,v2,w.states);if !k||!w.locallyModule(){return nil,false}
   first,k:=sourceWorkerExecutionLocally(s2b,v2,func(s3 *State,v3 *WorkerVerifierImpl)(VerificationResult,bool){
    s3a,k:=sourceMethodPostWellformedHeapCopy(s3,v3,w.states);if !k||!w.wellformedClass(){return nil,false}
    // Actual new class before posts,s(original),v.decider.pcs.
    original,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(original){return nil,false}
    pcs,k:=original.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
    record,k:=sourceMethodNewWellformednessRecord(posts,s,pcs);if !k{return nil,false}
    log,k:=sourceMethodNestedLog(v,w);if !k{return nil,false}
    id,k:=w.openScope(log,record);if !k{return nil,false}
    producer,k:=sourceMethodProducerDemand(w);if !k{return nil,false}
    sf,k:=sourceMethodNestedFresh(w);if !k{return nil,false}
    errorFactory,k:=w.contractError();if !k{return nil,false}
    prepared,k:=sourceWorkerProducerPrepare(s3a,sf,posts,errorFactory,v3,o.post,w.producer);if !k{return nil,false}
    return sourceMethodProducerTlcs(producer,prepared,func(_ *State,_ *WorkerVerifierImpl)(VerificationResult,bool){
     log,k:=sourceMethodNestedLog(v,w);if !k||!w.closeScope(log,id)||!w.locally.successModule(){return nil,false}
     return sourceNewSiliconSuccess()
    },w)
   },w.locally);if !k{return nil,false}
   // Original by-name &&: second locally only on nonfatal first.
   return sourceSiliconResultAnd(first,func()(VerificationResult,bool){
    if !w.locallyModule(){return nil,false}
    return sourceWorkerExecutionLocally(s2b,v2,func(s3 *State,v3 *WorkerVerifierImpl)(VerificationResult,bool){
     x,k:=sourceExecutorModule(w.executor.module);if !k{return nil,false}
     return sourceExecutorEmptyGraph(x,s3,prefix.body,v3,func(s4 *State,v4 *WorkerVerifierImpl)(VerificationResult,bool){
      // Original getDebugHeapLabel and getOrElse before independent
      // debug guard even when its String is never otherwise used.
      label,k:=w.debugLabel(v4,s4);if !k||!label.Known(){return nil,false}
      current:="finalHeapMissing";if label.IsDefined(){current=label.Get()};_=current
      debug,k:=sourceMethodProducerDebug(v4,w.states.actualProducer,w.debug);if !k||debug{return nil,false}
      consumer,k:=sourceMethodConsumerDemand(w);if !k{return nil,false}
      return sourceWorkerConsumesSelected(consumer,s4,posts,args.postViolated,v4,o.post,func(_ *State,_ sourceoption.Option[Term],_ *WorkerVerifierImpl)(VerificationResult,bool){
       if !w.locally.successModule(){return nil,false};return sourceNewSiliconSuccess()
      },w.consumer,w.positiveConsumer)
     },w.executor)
    },w.locally)
   })
  },w)
 },w.locally);if !k{return no,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderResetProverOptions(d){return no,false}
 log,k:=sourceMethodNestedLog(v,w);if !k||!w.closeMember(log)||!w.seqModule()||!w.singletonResult(result){return no,false}
 return sourcewriterlist.Literal[VerificationResult](result),true
}

func sourceMethodProducerDemand(w *sourceMethodNestedExecutionWitness)(*ProducerT,bool){
 if w.positiveProducer!=nil{return sourceProducerModule(w.positiveProducer.module)}
 return nil,w.producerModule!=nil&&w.producerModule()
}
func sourceMethodProducerTlcs(p *ProducerT,r *sourceWorkerProducerPrepared,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceMethodNestedExecutionWitness)(VerificationResult,bool){
 if w.positiveProducer!=nil{return sourceWorkerProducerTlcsSelected(p,r,q,w.positiveProducer)}
 return sourceWorkerProducerTlcsEmpty(r,q)
}

func sourceMethodConsumerDemand(w *sourceMethodNestedExecutionWitness)(*ConsumerT,bool){
 if w.positiveConsumer!=nil{return sourceConsumerModule(w.positiveConsumer.module)}
 return nil,w.consumerModule!=nil&&w.consumerModule()
}
