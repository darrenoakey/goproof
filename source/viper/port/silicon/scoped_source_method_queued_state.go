// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// DefaultMainVerifier.scala295–298 actual method initial State.copy
// with independent parallelizeBranches field, original derived vals.
package silicon
import "gobra-direct/viper/silver"
type sourceMethodQueuedStateWitness struct{
 self *sourceMethodQueuedStateWitness
 main *DefaultMainVerifierImpl
 config func()(*Config,bool)
 parallelize func(*Config)(bool,bool)
 defaults func(*State,int)bool
 class func()bool
}
func(w *sourceMethodQueuedStateWitness)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&m!=nil&&sourceMainVerifierKnown(&m.DefaultMainVerifierBase)&&w.config!=nil&&w.parallelize!=nil&&w.defaults!=nil&&w.class!=nil}
type sourceMethodQueuedStateOwner struct{self,prior *State;w *sourceMethodQueuedStateWitness;method *silver.Method;parallel bool}
func sourceMethodQueuedStateKnown(s *State)bool{
 if s==nil||s.sourceInitialState==nil{return false}
 o:=s.sourceInitialState;q:=o.queuedMethod
 return q!=nil&&q.self==s&&q.w.known(q.w.main)&&sourceInitialStateKnown(q.prior)&&sourceMemberStateFieldsKnown(s,o)&&sourceNoopRecorderKnown(o.recorder)&&o.functionRecorder==nil&&o.specification==nil&&o.predicateVerification==nil&&q.method==o.args.member.Get()&&q.parallel==o.parallelize&&o.methodVerification&&o.mayUpper
}
func sourceMethodQueuedStateCopy(m *DefaultMainVerifierImpl,s *State,method *silver.Method,w *sourceMethodQueuedStateWitness)(*State,bool){
 if !w.known(m)||!sourceInitialStateKnown(s)||s.sourceInitialState.args.member.Get()!=method{return nil,false}
 // Original actual global config getter and named argument before
 // generated copy default getters; selected false branch-parallelism.
 cfg,k:=w.config();if !k||cfg!=m.sourceMain.config{return nil,false}
 parallel,k:=w.parallelize(cfg);if !k||parallel{return nil,false}
 for i:=1;i<=50;i++{if i==11{continue};if !w.defaults(s,i){return nil,false}}
 if !w.class(){return nil,false}
 prior:=s.sourceInitialState
 // Original retained logical named/default primary fields, new owner.
 n:=&State{}
 o:=&sourceInitialStateOwner{
  self:n,w:prior.w,args:prior.args,store:prior.store,heap:prior.heap,oldHeaps:prior.oldHeaps,debugOldHeaps:prior.debugOldHeaps,
  ssCache:prior.ssCache,pmCache:prior.pmCache,currentBlock:prior.currentBlock,temporaryHeapRecord:prior.temporaryHeapRecord,
  parallelize:parallel,recordVisited:prior.recordVisited,retrying:prior.retrying,underJoin:prior.underJoin,
  conserving:prior.conserving,recordPossible:prior.recordPossible,triggerExp:prior.triggerExp,isEvalInOld:prior.isEvalInOld,
  exhaleExt:prior.exhaleExt,isInPackage:prior.isInPackage,assertReadOnly:prior.assertReadOnly,smDomainNeeded:prior.smDomainNeeded,
  visited:prior.visited,methodCfg:prior.methodCfg,invariantContexts:prior.invariantContexts,reserveHeaps:prior.reserveHeaps,
  arps:prior.arps,quantified:prior.quantified,packaging:prior.packaging,recorder:prior.recorder,
  possible:prior.possible,partiallyConsumed:prior.partiallyConsumed,scaling:prior.scaling,scalingExp:prior.scalingExp,
  reserveCfgs:prior.reserveCfgs,cache:prior.cache,qpTag:prior.qpTag,retryLevel:prior.retryLevel,
 }
 // Original independent member class tests, actual Method means
 // upper bounds true without respectFunctionPrePermAmounts demand.
 _,o.methodVerification=o.args.member.Get().(*silver.Method)
 if _,fn:=o.args.member.Get().(*silver.Function);fn{return nil,false}
 o.mayUpper=true;o.lastRetry=o.retryLevel==0;o.recordingHeaps=o.temporaryHeapRecord.IsDefined()
 o.queuedMethod=&sourceMethodQueuedStateOwner{self:n,prior:s,w:w,method:method,parallel:parallel};n.sourceInitialState=o
 return n,sourceMethodQueuedStateKnown(n)
}
