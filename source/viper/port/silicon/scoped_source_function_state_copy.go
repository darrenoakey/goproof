// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit.handleFunction first State.copy,
// selected FunctionData Left recorder, conserving generation/read-only.
// Actual generated copy defaults retain exact prior primary owners.
package silicon
import "gobra-direct/viper/silver"
type sourceFunctionStateCopyWitness struct{
 self *sourceFunctionStateCopyWitness
 recorder *sourceActualRecorderWitness
 defaultDemand func(*State,int)bool
 class func()bool
}
func(w *sourceFunctionStateCopyWitness)known()bool{return w!=nil&&w.self==w&&w.recorder.known()&&w.defaultDemand!=nil&&w.class!=nil}
func sourceFunctionStateKnown(s *State)bool{
 if s==nil||s.sourceInitialState==nil{return false};o:=s.sourceInitialState
 return o.specification==nil&&sourceFunctionRecorderStateFieldsKnown(s,o)
}
func sourceFunctionRecorderStateFieldsKnown(s *State,o *sourceInitialStateOwner)bool{
 return sourceMemberStateFieldsKnown(s,o)&&o.recorder==nil&&sourceActualRecorderKnown(o.functionRecorder)&&o.conserving&&!o.methodVerification&&o.args.member.IsDefined()&&o.args.member.Get()==o.functionRecorder.sourceActualRecorder.data.data.programFunction
}
func sourceFunctionInitialStateCopy(s *State,data *FunctionData,w *sourceFunctionStateCopyWitness)(*State,bool){
 if !w.known()||!sourceInitialStateKnown(s)||!sourceFunctionDataInitialKnown(data){return nil,false}
 prior:=s.sourceInitialState
 if prior.args.member.Get()!=data.programFunction{return nil,false}
 // Explicit named copy arguments are evaluated before omitted
 // generated default getters, with the original receiver retained.
 recorder,k:=sourceActualRecorderFunction(data,w.recorder);if !k{return nil,false}
 cfg,k:=prior.w.verifierConfig();if !k||cfg==nil{return nil,false};respect,k:=prior.w.respect(cfg);if !k{return nil,false}
 // Exactly primary copy defaults 1..50 excluding explicit 21,22,35;
 // no State.apply defaults or other collection factories are invoked.
 for i:=1;i<=50;i++{if i==21||i==22||i==35{continue};if !w.defaultDemand(s,i){return nil,false}}
 if !w.class(){return nil,false}
 // Logical primary owner values are retained; only the three named
 // fields change. Derived vals are independently recomputed below.
 next:=&State{}
 o:=&sourceInitialStateOwner{
  self:next,w:prior.w,args:prior.args,
  store:prior.store,heap:prior.heap,oldHeaps:prior.oldHeaps,debugOldHeaps:prior.debugOldHeaps,
  ssCache:prior.ssCache,pmCache:prior.pmCache,currentBlock:prior.currentBlock,temporaryHeapRecord:prior.temporaryHeapRecord,
  parallelize:prior.parallelize,recordVisited:prior.recordVisited,retrying:prior.retrying,underJoin:prior.underJoin,
  conserving:true,recordPossible:prior.recordPossible,triggerExp:prior.triggerExp,isEvalInOld:prior.isEvalInOld,
  exhaleExt:prior.exhaleExt,isInPackage:prior.isInPackage,assertReadOnly:!respect,smDomainNeeded:prior.smDomainNeeded,
  visited:prior.visited,methodCfg:prior.methodCfg,invariantContexts:prior.invariantContexts,reserveHeaps:prior.reserveHeaps,
  arps:prior.arps,quantified:prior.quantified,packaging:prior.packaging,functionRecorder:recorder,
  possible:prior.possible,partiallyConsumed:prior.partiallyConsumed,scaling:prior.scaling,scalingExp:prior.scalingExp,
  reserveCfgs:prior.reserveCfgs,cache:prior.cache,qpTag:prior.qpTag,retryLevel:prior.retryLevel,
 }
 // Original State class constructor order, actual selected Function.
 _,o.methodVerification=o.args.member.Get().(*silver.Method)
 if _,fn:=o.args.member.Get().(*silver.Function);!fn{return nil,false}
 cfg,k=prior.w.verifierConfig();if !k||cfg==nil{return nil,false};o.mayUpper,k=prior.w.respect(cfg);if !k{return nil,false}
 o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 next.sourceInitialState=o;return next,sourceFunctionStateKnown(next)
}
