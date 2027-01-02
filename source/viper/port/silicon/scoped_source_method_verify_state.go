// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// MethodSupporter.scala84–91 original selected State.copy and
// no-debug branch, no duplicate original State defaults.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMethodVerifyStateWitness struct{
 self *sourceMethodVerifyStateWitness
 store *sourceMethodStoreWitness
 state *sourceSpecificationStateWitness
 heapDefault func(*DefaultHeapSupporterT)(bool,bool)
 debugMapModule,mapVarargs func()bool
 mapIterator func()(bool,bool)
 producerDebug func(*WorkerVerifierImpl)(bool,bool)
 actualProducer *sourceProducerModuleWitness
}
func(w *sourceMethodVerifyStateWitness)known()bool{return w!=nil&&w.self==w&&w.store!=nil&&w.state.known()&&w.heapDefault!=nil&&w.debugMapModule!=nil&&w.mapVarargs!=nil&&w.mapIterator!=nil&&((w.producerDebug!=nil&&w.actualProducer==nil)||(w.producerDebug==nil&&w.actualProducer!=nil))}
type sourceMethodVerifyStateOwner struct{
 self *State;w *sourceMethodVerifyStateWitness
 args *sourceMethodStoreResult
 heap *ListBackedHeap
 old,debugOld scala21318treeseqmap.SourceValueTreeSeqMap
}
func sourceMethodVerifyStateKnown(s *State)bool{
 if s==nil||s.sourceInitialState==nil{return false};o:=s.sourceInitialState;r:=o.methodVerify
 if r==nil||r.self!=s||!r.w.known()||r.args==nil||r.args.self!=r.args||r.args.w!=r.w.store||!sourceMethodQueuedStateKnown(r.args.prefix.state)||!sourceMemberStateFieldsKnown(s,o)||o.store!=r.args.store||o.heap!=r.heap||o.methodCfg!=r.args.prefix.body||!silver.ScopedSourceCfgKnown(o.methodCfg)||!sourceNoopRecorderKnown(o.recorder)||o.queuedMethod!=nil||!o.methodVerification||!o.mayUpper{return false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k||old!=r.old||!old.Known(){return false}
 dbg,k:=o.debugOldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);return k&&dbg==r.debugOld&&dbg.Known()
}
func sourceMethodVerifyState(r *sourceMethodStoreResult,w *sourceMethodVerifyStateWitness)(*State,bool){
 if r==nil||r.self!=r||!w.known()||r.w!=w.store||!sourceMethodQueuedStateKnown(r.prefix.state)||!sourceStateStoreKnown(r.store){return nil,false}
 s:=r.prefix.state;prior:=s.sourceInitialState;sw:=w.state
 worker,k:=r.prefix.w.supporter.verifier.(*WorkerVerifierImpl);if !k||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase){return nil,false}
 hs,k:=worker.HeapSupporter().(*DefaultHeapSupporterT);if !k||hs!=worker.sourceBase.heap||hs!=DefaultHeapSupporter{return nil,false}
 if _,k:=silver.ScopedSourceProgramFieldsOf(prior.args.program);!k{return nil,false}
 // Original actual omitted mayDefineNewVars default after explicit
 // original program and verifier, then independent Heap().
 def,k:=w.heapDefault(hs);if !k||!def{return nil,false}
 h,k:=sourceStateHeapEmpty(prior.w.storeHeap);if !k{return nil,false}
 old,k:=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(func()bool{
  module,k:=sw.stateModule();if !k||module!=StateObj||module.sourceState==nil||module.sourceState.w!=prior.w{return false}
  actual,k:=sw.oldHeapsValue(module);if !k||actual==nil{return false};same,k:=prior.w.empty.same(actual,module.sourceState.oldHeapsModule);return k&&same
 },sw.mapVarargs,sw.mapIterator);if !k{return nil,false}
 dbg,k:=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(w.debugMapModule,w.mapVarargs,w.mapIterator);if !k{return nil,false}
 cfg:=r.prefix.body;if !silver.ScopedSourceCfgKnown(cfg){return nil,false}
 // Original explicit g,h,oldHeaps,debugOldHeaps,methodCfg then
 // 45 omitted copy defaults before original case-class allocation.
 for i:=1;i<=50;i++{if i==1||i==2||i==8||i==9||i==14{continue};if !sw.defaults(s,i){return nil,false}}
 if !sw.class(){return nil,false}
 next:=&State{}
 o:=&sourceInitialStateOwner{
  self:next,w:prior.w,args:prior.args,store:r.store,heap:h,oldHeaps:old,debugOldHeaps:dbg,
  ssCache:prior.ssCache,pmCache:prior.pmCache,currentBlock:prior.currentBlock,temporaryHeapRecord:prior.temporaryHeapRecord,
  parallelize:prior.parallelize,recordVisited:prior.recordVisited,retrying:prior.retrying,underJoin:prior.underJoin,
  conserving:prior.conserving,recordPossible:prior.recordPossible,triggerExp:prior.triggerExp,isEvalInOld:prior.isEvalInOld,
  exhaleExt:prior.exhaleExt,isInPackage:prior.isInPackage,assertReadOnly:prior.assertReadOnly,smDomainNeeded:prior.smDomainNeeded,
  visited:prior.visited,methodCfg:cfg,invariantContexts:prior.invariantContexts,reserveHeaps:prior.reserveHeaps,
  arps:prior.arps,quantified:prior.quantified,packaging:prior.packaging,recorder:prior.recorder,
  possible:prior.possible,partiallyConsumed:prior.partiallyConsumed,scaling:prior.scaling,scalingExp:prior.scalingExp,
  reserveCfgs:prior.reserveCfgs,cache:prior.cache,qpTag:prior.qpTag,retryLevel:prior.retryLevel,
 }
 _,o.methodVerification=o.args.member.Get().(*silver.Method);if _,fn:=o.args.member.Get().(*silver.Function);fn{return nil,false}
 o.mayUpper=true;o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 o.methodVerify=&sourceMethodVerifyStateOwner{self:next,w:w,args:r,heap:h,old:old,debugOld:dbg};next.sourceInitialState=o
 if !sourceMethodVerifyStateKnown(next){return nil,false}
 // Original producer.debugOn selected false; s0 is the same State.
 debug,k:=sourceMethodProducerDebug(worker,w.actualProducer,w.producerDebug);if !k||debug{return nil,false}
 return next,true
}

func sourceMethodProducerDebug(v *WorkerVerifierImpl,actual *sourceProducerModuleWitness,external func(*WorkerVerifierImpl)(bool,bool))(bool,bool){
 if actual!=nil{if external!=nil{return false,false};x,k:=sourceProducerModule(actual);if !k{return false,false};return sourceProducerDebug(x,actual)}
 if external==nil{return false,false};return external(v)
}
