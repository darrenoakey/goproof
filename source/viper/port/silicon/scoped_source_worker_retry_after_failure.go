// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// ExecutionFlowController.scala128–158 actual selected retry
// alternative, original Minimal consolidation and empty removed layers.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceWorkerRetryWitness struct{
 self *sourceWorkerRetryWitness
 root *sourceWorkerTryOrFailWitness
 minimal *sourceMinimalConsolidatorWitness
 annotations *sourceInitialAnnotationModesWitness
 config func()(*Config,bool)
 exhaleMode func(*Config,bool)(ExhaleMode,bool)
 recordClass,popPredef func()bool
 log func(*WorkerVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*CommentRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
}
func(w *sourceWorkerRetryWitness)known(v *WorkerVerifierImpl,root *sourceWorkerTryOrFailWitness)bool{return w!=nil&&w.self==w&&w.root==root&&root.retry==w&&root.known(v)&&w.minimal.known(v)&&w.annotations.known()&&w.config!=nil&&w.exhaleMode!=nil&&w.recordClass!=nil&&w.popPredef!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil}
func sourceWorkerRetryLog(v *WorkerVerifierImpl,w *sourceWorkerRetryWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceWorkerRetryExhaleMode(s *State,v *WorkerVerifierImpl,qp bool,w *sourceWorkerRetryWitness)(bool,bool){
 // Original currentMember.flatMap; actual AnnotationSupporter receiver
 // and reporter only in Some, retained actual inner option.
 member:=s.sourceInitialState.args.member;if !member.Known(){return false,false}
 option:=sourceoption.None[ExhaleMode]()
 if member.IsDefined(){
  a,k:=w.annotations.module();if !k||a!=AnnotationSupporter{return false,false}
  option,k=sourceInitialAnnotationExhale(a,member.Get(),v.Reporter(),qp,w.annotations);if !k||!option.Known(){return false,false}
 }
 if option.IsDefined(){
  mode:=option.Get()
  g,k:=w.annotations.exhale(0);if !k||g!=Greedy{return false,false};if mode==g{return false,true}
  m,k:=w.annotations.exhale(1);if !k||m!=MoreComplete{return false,false};if mode==m{return true,true}
  od,k:=w.annotations.exhale(2);if !k||od!=MoreCompleteOnDemand{return false,false};if mode==od{return true,true};return false,false
 }
 // Original fallback actual current Config.exhaleMode/QP and
 // independent stable Greedy singleton on right of !=.
 c,k:=w.config();if !k||c==nil||c!=v.sourceBase.config{return false,false}
 mode,k:=w.exhaleMode(c,qp);if !k||mode==nil{return false,false}
 greedy,k:=w.annotations.exhale(0);if !k||greedy!=Greedy{return false,false}
 switch mode{case Greedy,MoreComplete,MoreCompleteOnDemand:return mode!=greedy,true};return false,false
}
func sourceWorkerRetryAfterFailure[R any](s *State,v *WorkerVerifierImpl,mark int32,action func(*State,*WorkerVerifierImpl,func(*State,R,*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool),q func(*State,R,*WorkerVerifierImpl)(VerificationResult,bool),root *sourceWorkerTryOrFailWitness,w *sourceWorkerRetryWitness)(VerificationResult,bool){
 if !w.known(v,root)||!sourceMethodExecutionStateKnown(s)||action==nil||q==nil{return nil,false}
 // Original v.decider.pcs.popUntilMark(beforeTryMark) then actual
 // stateConsolidator(s).consolidate(s,v). Minimal selected identity.
 d,k:=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k||!sourcePathStackPopUntilMarkEmpty(pcs,mark,w.popPredef){return nil,false}
 consolidation,k:=sourceWorkerMinimalConsolidator(v,s,w.minimal);if !k{return nil,false}
 s0:=consolidation.Consolidate(s,v);if s0!=s||!sourceMethodExecutionStateKnown(s0){return nil,false}
 // Original new Retry CommentRecord class then independent actual
 // decider.pcs, followed by original log receiver/open.
 if !w.recordClass(){return nil,false};d,k=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
 pcs,k=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 rec,k:=sourceNewRetryCommentRecord(s0,pcs);if !k{return nil,false}
 log,k:=sourceWorkerRetryLog(v,w);if !k{return nil,false};id,k:=w.open(log,rec);if !k{return nil,false}
 // Independent original temporaryMCE and temporaryMCEQP before
 // retry copy, explicit retryLevel original s, retrying true.
 mce,k:=sourceWorkerRetryExhaleMode(s0,v,false,w);if !k{return nil,false}
 mceQP,k:=sourceWorkerRetryExhaleMode(s0,v,true,w);if !k{return nil,false}
 retry,k:=sourceMethodRetryModeCopy(s0,true,s.sourceInitialState.retryLevel,mce,mceQP,root.state);if !k{return nil,false}
 return action(retry,v,func(s1 *State,r R,v1 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original closeScope then independent original s0 mce fields
  // and fresh copy retrying false, retryLevel default from s1.
  log,k:=sourceWorkerRetryLog(v1,w);if !k||!w.close(log,id){return nil,false}
  next,k:=sourceMethodRetryModeCopy(s1,false,s1.sourceInitialState.retryLevel,s0.sourceInitialState.args.mce,s0.sourceInitialState.args.mceQP,root.state);if !k{return nil,false}
  return q(next,r,v1)
 })
}
