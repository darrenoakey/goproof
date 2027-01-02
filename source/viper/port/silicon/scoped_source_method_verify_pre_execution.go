// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// MethodSupporter.scala92–103 actual pre-execution selected false
// printMethodCFGs and disabled dependency analysis.
package silicon
import "gobra-direct/viper/silver"
type sourceMethodPreExecutionWitness struct{
 self *sourceMethodPreExecutionWitness
 state *sourceMethodVerifyStateWitness
 duplicate *sourcePathDuplicateWitness
 config func()(*Config,bool)
 printCFG func(*Config)(bool,bool)
 noop *sourceNoopAnalysisWitness
 join *silver.ScopedSourceSiliconEvalStackJoinWitness
 atomicSet func(any,int32)bool
}
type sourceMethodPreExecutionOwner struct{
 self *sourceMethodPreExecutionOwner
 w *sourceMethodPreExecutionWitness
 state *State
 emptyPCS *LayeredPathConditionStack
 pre,post *NoopAnalysisInfosT
}
func sourceMethodVerifyPreExecution(s *State,w *sourceMethodPreExecutionWitness)(*sourceMethodPreExecutionOwner,bool){
 if !sourceMethodVerifyStateKnown(s)||w==nil||w.self!=w||w.state!=s.sourceInitialState.methodVerify.w||w.duplicate==nil||w.config==nil||w.printCFG==nil||!w.noop.known()||w.join==nil||w.atomicSet==nil{return nil,false}
 worker,k:=s.sourceInitialState.methodVerify.args.prefix.w.supporter.verifier.(*WorkerVerifierImpl);if !k||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase){return nil,false}
 // Original v.decider.pcs.duplicate on actual current owner.
 d,k:=worker.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 empty,k:=sourcePathStackDuplicate(pcs,w.duplicate);if !k{return nil,false}
 cfg,k:=w.config();if !k||cfg!=worker.sourceBase.config{return nil,false}
 print,k:=w.printCFG(cfg);if !k||print{return nil,false}
 // Original independent defaultAnalysisInfos receiver demands before
 // each fresh EvalStackDependencyAnalysisJoin (Sink,Up)/(Source,Down).
 get:=func(pre bool)(*NoopAnalysisInfosT,bool){
  actual,k:=worker.Decider().(*DefaultDeciderT);if !k{return nil,false}
  info,k:=sourceDefaultDeciderAnalysisInfos(actual,w.noop);if !k{return nil,false}
  j,k:=silver.ScopedSourceSiliconEvalStackJoin(pre,w.join);if !k||!silver.ScopedSourceSiliconEvalStackJoinKnown(j){return nil,false}
  r,k:=info.WithJoinInfo(j).(*NoopAnalysisInfosT);return r,k&&r==info&&sourceNoopAnalysisKnown(r,w.noop)
 }
 pre,k:=get(true);if !k{return nil,false}
 post,k:=get(false);if !k{return nil,false}
 // Actual inherited retained AtomicInteger owner; physical set
 // effect required, no new AtomicInteger or guessed counter.
 o:=worker.sourceBase;if o==nil||!o.w.knownAtomic(o.atomic)||!w.atomicSet(o.atomic,0){return nil,false}
 r:=&sourceMethodPreExecutionOwner{w:w,state:s,emptyPCS:empty,pre:pre,post:post};r.self=r
 return r,true
}
