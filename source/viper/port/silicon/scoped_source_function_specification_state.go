// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit.scala checkSpecificationWelldefinedness
// State.copy(g,h,oldHeaps), selected non-mask HeapSupporter and debug off.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceSpecificationStateWitness struct{
 self *sourceSpecificationStateWitness
 defaults func(*State,int)bool
 class func()bool
 stateModule func()(*StateObjT,bool)
 oldHeapsValue func(*StateObjT)(any,bool)
 mapVarargs func()bool
 mapIterator func()(bool,bool)
 debug func()(bool,bool)
}
func(w *sourceSpecificationStateWitness)known()bool{return w!=nil&&w.self==w&&w.defaults!=nil&&w.class!=nil&&w.stateModule!=nil&&w.oldHeapsValue!=nil&&w.mapVarargs!=nil&&w.mapIterator!=nil&&w.debug!=nil}
type sourceSpecificationStateOwner struct{
 self *State;prior *State;w *sourceSpecificationStateWitness
 store *MapBackedStore;heap *ListBackedHeap
 old scala21318treeseqmap.SourceValueTreeSeqMap
 kind int
}
func sourceSpecificationStateKnown(s *State)bool{
 if s==nil||s.sourceInitialState==nil{return false}
 o:=s.sourceInitialState;v:=o.specification
 actualOld,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap)
 if !k||v==nil||actualOld!=v.old||v.self!=s||!v.w.known()||!sourceFunctionRecorderStateFieldsKnown(s,o)||v.store!=o.store||v.heap!=o.heap||!v.old.Known()||v.prior==s{return false}
 if v.kind==0{return sourceFunctionStateKnown(v.prior)}
 if v.kind==132||v.kind==232||v.kind==26||v.kind==102||v.kind==146||v.kind==246{return sourceSpecificationStateKnown(v.prior)}
 return false
}
func sourceFunctionSpecificationState(x *DefaultFunctionsSupporterT,s *State,g *MapBackedStore,w *sourceSpecificationStateWitness)(*State,bool){
 if !w.known()||!sourceFunctionsSupporterKnown(x)||!sourceFunctionStateKnown(s)||!sourceStateStoreKnown(g){return nil,false}
 prior:=s.sourceInitialState
 if g.sourceStore.w!=prior.w.storeHeap{return nil,false}
 // Original first g (already constructed), then v.heapSupporter
 // receiver, then actual program/v/mayDefineNewVars=false arguments.
 v,k:=x.verifier.(*DefaultMainVerifierImpl);if !k||!sourceMainVerifierKnown(&v.DefaultMainVerifierBase){return nil,false}
 hs,k:=v.HeapSupporter().(*DefaultHeapSupporterT);if !k||hs!=v.sourceBase.heap||hs!=DefaultHeapSupporter{return nil,false}
 if _,k:=silver.ScopedSourceProgramFieldsOf(prior.args.program);!k{return nil,false}
 // Actual DefaultHeapSupporter.getEmptyHeap ignores all three arguments
 // and calls the original Heap() factory; no masked alternative.
 h,k:=sourceStateHeapEmpty(prior.w.storeHeap);if !k{return nil,false}
 // Original independent State.OldHeaps retained actual Map companion,
 // followed by fresh Map() literal (not canonical Map.empty).
 old,k:=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(func()bool{
  module,k:=w.stateModule();if !k||module!=StateObj||module.sourceState==nil||module.sourceState.w!=prior.w{return false}
  actual,k:=w.oldHeapsValue(module);if !k||actual==nil{return false};same,k:=prior.w.empty.same(actual,module.sourceState.oldHeapsModule);return k&&same
 },w.mapVarargs,w.mapIterator);if !k{return nil,false}
 // Original generated copy default accessors: all primary fields
 // except g=1, h=2, oldHeaps=8, after explicit argument evaluation.
 for i:=1;i<=50;i++{if i==1||i==2||i==8{continue};if !w.defaults(s,i){return nil,false}}
 if !w.class(){return nil,false}
 next:=&State{}
 o:=&sourceInitialStateOwner{
  self:next,w:prior.w,args:prior.args,store:g,heap:h,oldHeaps:old,debugOldHeaps:prior.debugOldHeaps,
  ssCache:prior.ssCache,pmCache:prior.pmCache,currentBlock:prior.currentBlock,temporaryHeapRecord:prior.temporaryHeapRecord,
  parallelize:prior.parallelize,recordVisited:prior.recordVisited,retrying:prior.retrying,underJoin:prior.underJoin,
  conserving:prior.conserving,recordPossible:prior.recordPossible,triggerExp:prior.triggerExp,isEvalInOld:prior.isEvalInOld,
  exhaleExt:prior.exhaleExt,isInPackage:prior.isInPackage,assertReadOnly:prior.assertReadOnly,smDomainNeeded:prior.smDomainNeeded,
  visited:prior.visited,methodCfg:prior.methodCfg,invariantContexts:prior.invariantContexts,reserveHeaps:prior.reserveHeaps,
  arps:prior.arps,quantified:prior.quantified,packaging:prior.packaging,functionRecorder:prior.functionRecorder,
  possible:prior.possible,partiallyConsumed:prior.partiallyConsumed,scaling:prior.scaling,scalingExp:prior.scalingExp,
  reserveCfgs:prior.reserveCfgs,cache:prior.cache,qpTag:prior.qpTag,retryLevel:prior.retryLevel,
 }
 // Fresh derived State vals, original selected function branch.
 _,o.methodVerification=o.args.member.Get().(*silver.Method)
 if _,fn:=o.args.member.Get().(*silver.Function);!fn{return nil,false}
 cfg,k:=prior.w.verifierConfig();if !k||cfg==nil{return nil,false};o.mayUpper,k=prior.w.respect(cfg);if !k{return nil,false}
 o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 o.specification=&sourceSpecificationStateOwner{self:next,prior:s,w:w,store:g,heap:h,old:old}
 next.sourceInitialState=o
 // Original s0 debugOn guard; selected false returns identical s.
 dbg,k:=w.debug();if !k||dbg{return nil,false};return next,sourceSpecificationStateKnown(next)
}
