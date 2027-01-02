// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Evaluator.scala132–147 fresh function State.copy before
// and after selected ordinary leaf, same retained function recorder.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scala21318treeseqmap")
func sourceFunctionEvalCopy(s,original *State,kind int,w *sourceSpecificationStateWitness)(*State,bool){
 if kind!=132&&kind!=232&&kind!=26&&kind!=102{return nil,false}
 return sourceFunctionCopyWithRetry(s,original,kind,0,w)
}
func sourceFunctionCopyWithRetry(s,original *State,kind int,retry int32,w *sourceSpecificationStateWitness)(*State,bool){
 if !w.known()||!sourceSpecificationStateKnown(s)||!sourceSpecificationStateKnown(original)||(kind!=132&&kind!=232&&kind!=26&&kind!=102&&kind!=146&&kind!=246){return nil,false}
 prior:=s.sourceInitialState;base:=original.sourceInitialState
 // Original selected nonextended eval heap stays h, explicit reserve
 // Nil/exhaleExt=false then reverse captured h/reserve/exhale, all
 // physical heap owners retained in selected no-resource state.
 if prior.exhaleExt||base.exhaleExt||!prior.reserveHeaps.IsEmpty()||!base.reserveHeaps.IsEmpty()||prior.heap!=base.heap||prior.recordPossible{return nil,false}
 old,k:=prior.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k||!old.Known(){return nil,false}
 // Original generated copy defaults except h2,reserveHeaps30,
 // exhaleExt32, before actual fresh State case class.
 for i:=1;i<=50;i++{
  explicit:=false
  switch kind{case 132,232:explicit=i==2||i==30||i==32;case 26:explicit=i==2||i==26;case 102:explicit=i==2;case 146,246:explicit=i==46}
  if explicit{continue};if !w.defaults(s,i){return nil,false}
 }
 if !w.class(){return nil,false}
 next:=&State{}
 o:=&sourceInitialStateOwner{
  self:next,w:prior.w,args:prior.args,store:prior.store,heap:base.heap,oldHeaps:old,debugOldHeaps:prior.debugOldHeaps,
  ssCache:prior.ssCache,pmCache:prior.pmCache,currentBlock:prior.currentBlock,temporaryHeapRecord:prior.temporaryHeapRecord,
  parallelize:prior.parallelize,recordVisited:prior.recordVisited,retrying:prior.retrying,underJoin:prior.underJoin,
  conserving:prior.conserving,recordPossible:prior.recordPossible,triggerExp:prior.triggerExp,isEvalInOld:prior.isEvalInOld,
  exhaleExt:base.exhaleExt,isInPackage:prior.isInPackage,assertReadOnly:prior.assertReadOnly,smDomainNeeded:prior.smDomainNeeded,
  visited:prior.visited,methodCfg:prior.methodCfg,invariantContexts:prior.invariantContexts,reserveHeaps:base.reserveHeaps,
  arps:prior.arps,quantified:prior.quantified,packaging:prior.packaging,functionRecorder:prior.functionRecorder,
  possible:prior.possible,partiallyConsumed:prior.partiallyConsumed,scaling:prior.scaling,scalingExp:prior.scalingExp,
  reserveCfgs:prior.reserveCfgs,cache:prior.cache,qpTag:prior.qpTag,retryLevel:prior.retryLevel,
 }
 if kind==102||kind==146||kind==246{
  o.reserveHeaps=prior.reserveHeaps;o.exhaleExt=prior.exhaleExt
  if kind==146||kind==246{o.heap=prior.heap;o.retryLevel=retry}
 }
 if kind==26{
  // Original Consumer continuation copies explicit h and captured
  // original partiallyConsumedHeap, rather than eval reserve flags.
  o.partiallyConsumed=base.partiallyConsumed
  o.reserveHeaps=prior.reserveHeaps
  o.exhaleExt=prior.exhaleExt
 }
 // Actual fresh State derived function branch and independent Config.
 _,o.methodVerification=o.args.member.Get().(*silver.Method);if _,fn:=o.args.member.Get().(*silver.Function);!fn{return nil,false}
 cfg,k:=prior.w.verifierConfig();if !k||cfg==nil{return nil,false};o.mayUpper,k=prior.w.respect(cfg);if !k{return nil,false}
 o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 o.specification=&sourceSpecificationStateOwner{self:next,prior:s,w:w,store:o.store,heap:o.heap,old:old,kind:kind};next.sourceInitialState=o
 return next,sourceSpecificationStateKnown(next)
}
