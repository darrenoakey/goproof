// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// MethodSupporter.scala109–120 selected oldHeaps and empty heap copy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMethodNestedStateWitness struct{
 self *sourceMethodNestedStateWitness
 defaults func(*State,int)bool
 class func()bool
 arrowPredef func()bool
 preLabel func()(scala21318treeseqmap.SourceTreeSeqKey,bool)
 arrowAssoc func(scala21318treeseqmap.SourceTreeSeqKey)bool
 heapDefault func(*DefaultHeapSupporterT)(bool,bool)
 producerDebug func(*WorkerVerifierImpl)(bool,bool)
 actualProducer *sourceProducerModuleWitness
}
func(w *sourceMethodNestedStateWitness)known()bool{return w!=nil&&w.self==w&&w.defaults!=nil&&w.class!=nil&&w.arrowPredef!=nil&&w.preLabel!=nil&&w.arrowAssoc!=nil&&w.heapDefault!=nil&&((w.producerDebug!=nil&&w.actualProducer==nil)||(w.producerDebug==nil&&w.actualProducer!=nil))}
type sourceMethodNestedStateOwner struct{
 self,prior *State;w *sourceMethodNestedStateWitness
 kind int;old scala21318treeseqmap.SourceValueTreeSeqMap;heap *ListBackedHeap;store *MapBackedStore
 retrying,mce,mceQP bool;retry int32
}
func sourceMethodExecutionStateKnown(s *State)bool{
 if sourceMethodVerifyStateKnown(s){return true}
 if s==nil||s.sourceInitialState==nil{return false}
 o:=s.sourceInitialState;r:=o.methodNested
 if r==nil||r.self!=s||r.prior==nil||r.prior==s||!r.w.known()||!sourceMemberStateFieldsKnown(s,o)||o.methodVerify!=nil||o.queuedMethod!=nil||!o.methodVerification||!o.mayUpper||!sourceNoopRecorderKnown(o.recorder)||!silver.ScopedSourceCfgKnown(o.methodCfg)||r.heap!=o.heap||r.store!=o.store{return false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k||old!=r.old||!old.Known(){return false}
 if r.kind==346||r.kind==448{if o.retrying!=r.retrying||o.args.mce!=r.mce||o.args.mceQP!=r.mceQP||o.retryLevel!=r.retry||o.retrying!=(r.kind==346){return false}}
 switch r.kind{case 8,132:return sourceMethodExecutionStateKnown(r.prior);case 2:return r.prior.sourceInitialState!=nil&&r.prior.sourceInitialState.methodNested!=nil&&r.prior.sourceInitialState.methodNested.kind==8&&sourceMethodExecutionStateKnown(r.prior);case 26,101,102,230,232,146,246,346,448:return r.prior.sourceInitialState!=nil&&r.prior.sourceInitialState.methodNested!=nil&&sourceMethodExecutionStateKnown(r.prior)}
 return false
}
func sourceMethodNestedCopy(s *State,old scala21318treeseqmap.SourceValueTreeSeqMap,h *ListBackedHeap,ordinal int,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s){return nil,false};return sourceMethodNestedCopyWithStore(s,old,h,s.sourceInitialState.store,ordinal,w)
}
func sourceMethodNestedCopyWithStore(s *State,old scala21318treeseqmap.SourceValueTreeSeqMap,h *ListBackedHeap,g *MapBackedStore,ordinal int,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s){return nil,false};return sourceMethodNestedCopyWithRetry(s,old,h,g,ordinal,s.sourceInitialState.retryLevel,w)
}
func sourceMethodNestedCopyWithRetry(s *State,old scala21318treeseqmap.SourceValueTreeSeqMap,h *ListBackedHeap,g *MapBackedStore,ordinal int,retry int32,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s){return nil,false}
 o:=s.sourceInitialState
 return sourceMethodNestedCopyQualified(s,old,h,g,ordinal,retry,o.retrying,o.args.mce,o.args.mceQP,w)
}
// Original retrying branch copies explicit 19,46,48,49 then
// callback restores explicit 19,48,49; exact remaining defaults.
func sourceMethodRetryModeCopy(s *State,retrying bool,retry int32,mce,mceQP bool,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s){return nil,false};o:=s.sourceInitialState
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 kind:=448;if retrying{kind=346}
 return sourceMethodNestedCopyQualified(s,old,o.heap,o.store,kind,retry,retrying,mce,mceQP,w)
}
func sourceMethodNestedCopyQualified(s *State,old scala21318treeseqmap.SourceValueTreeSeqMap,h *ListBackedHeap,g *MapBackedStore,ordinal int,retry int32,retrying,mce,mceQP bool,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||!w.known()||!old.Known()||!sourceStateHeapKnown(h)||!sourceStateStoreKnown(g)||(ordinal!=8&&ordinal!=2&&ordinal!=26&&ordinal!=101&&ordinal!=102&&ordinal!=132&&ordinal!=230&&ordinal!=232&&ordinal!=146&&ordinal!=246&&ordinal!=346&&ordinal!=448){return nil,false}
 if ordinal!=146&&ordinal!=246&&ordinal!=346&&retry!=s.sourceInitialState.retryLevel{return nil,false}
 original:=ordinal;if original>=100{original%=100}
 for i:=1;i<=50;i++{if i==original||(ordinal==26||ordinal==230)&&i==2||(ordinal==132||ordinal==232)&&(i==2||i==30)||ordinal==346&&(i==19||i==48||i==49)||ordinal==448&&(i==19||i==49){continue};if !w.defaults(s,i){return nil,false}}
 if !w.class(){return nil,false}
 prior:=s.sourceInitialState;next:=&State{}
 args:=prior.args;args.mce,args.mceQP=mce,mceQP
 o:=&sourceInitialStateOwner{
  self:next,w:prior.w,args:args,store:g,heap:h,oldHeaps:old,debugOldHeaps:prior.debugOldHeaps,
  ssCache:prior.ssCache,pmCache:prior.pmCache,currentBlock:prior.currentBlock,temporaryHeapRecord:prior.temporaryHeapRecord,
  parallelize:prior.parallelize,recordVisited:prior.recordVisited,retrying:retrying,underJoin:prior.underJoin,
  conserving:prior.conserving,recordPossible:prior.recordPossible,triggerExp:prior.triggerExp,isEvalInOld:prior.isEvalInOld,
  exhaleExt:prior.exhaleExt,isInPackage:prior.isInPackage,assertReadOnly:prior.assertReadOnly,smDomainNeeded:prior.smDomainNeeded,
  visited:prior.visited,methodCfg:prior.methodCfg,invariantContexts:prior.invariantContexts,reserveHeaps:prior.reserveHeaps,
  arps:prior.arps,quantified:prior.quantified,packaging:prior.packaging,recorder:prior.recorder,
  possible:prior.possible,partiallyConsumed:prior.partiallyConsumed,scaling:prior.scaling,scalingExp:prior.scalingExp,
  reserveCfgs:prior.reserveCfgs,cache:prior.cache,qpTag:prior.qpTag,retryLevel:retry,
 }
 _,o.methodVerification=o.args.member.Get().(*silver.Method);if _,fn:=o.args.member.Get().(*silver.Function);fn{return nil,false}
 o.mayUpper=true;o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 o.methodNested=&sourceMethodNestedStateOwner{self:next,prior:s,w:w,kind:ordinal,old:old,heap:h,store:g,retrying:retrying,mce:mce,mceQP:mceQP,retry:retry};next.sourceInitialState=o
 return next,sourceMethodExecutionStateKnown(next)
}
func sourceMethodPreHeapCopy(s *State,v *WorkerVerifierImpl,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||!w.known()||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase){return nil,false}
 o:=s.sourceInitialState
 // Original oldHeaps receiver before ArrowAssoc PRE label and
 // independent h argument; actual witnessed String key retained.
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k||!old.Known(){return nil,false}
 if !w.arrowPredef(){return nil,false}
 label,k:=w.preLabel();if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(label,"old"){return nil,false}
 if !w.arrowAssoc(label){return nil,false}
 heap:=o.heap
 pair,k:=scala21318treeseqmap.NewSourceValueTreeSeqPair(label,heap);if !k||pair==nil{return nil,false}
 updated,k:=old.Updated(label,heap);if !k{return nil,false}
 n,k:=sourceMethodNestedCopy(s,updated,o.heap,8,w);if !k{return nil,false}
 debug,k:=sourceMethodProducerDebug(v,w.actualProducer,w.producerDebug);if !k||debug{return nil,false}
 return n,true
}
func sourceMethodPostWellformedHeapCopy(s *State,v *WorkerVerifierImpl,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||s.sourceInitialState.methodNested==nil||s.sourceInitialState.methodNested.kind!=8||!w.known()||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase){return nil,false}
 o:=s.sourceInitialState
 hs,k:=v.HeapSupporter().(*DefaultHeapSupporterT);if !k||hs!=v.sourceBase.heap||hs!=DefaultHeapSupporter{return nil,false}
 if _,k:=silver.ScopedSourceProgramFieldsOf(o.args.program);!k{return nil,false}
 def,k:=w.heapDefault(hs);if !k||!def{return nil,false}
 h,k:=sourceStateHeapEmpty(o.w.storeHeap);if !k{return nil,false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 return sourceMethodNestedCopy(s,old,h,2,w)
}
