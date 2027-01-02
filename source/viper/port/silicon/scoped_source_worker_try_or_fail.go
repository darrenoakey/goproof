// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// ExecutionFlowController.scala102–178 selected original first action
// success or nonfatal result, actual retryLevel State copy.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceWorkerTryOrFailWitness struct{
 self *sourceWorkerTryOrFailWitness
 worker *WorkerVerifierImpl
 mark *sourcePathStackMarkWitness
 state *sourceMethodNestedStateWitness
 retry *sourceWorkerRetryWitness
}
func(w *sourceWorkerTryOrFailWitness)known(v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&w.worker==v&&v!=nil&&sourceWorkerVerifierKnown(&v.WorkerVerifierBase)&&w.mark!=nil&&w.state.known()}
func sourceWorkerRetryCopy(s *State,retry int32,kind int,w *sourceMethodNestedStateWitness)(*State,bool){
 if !sourceMethodExecutionStateKnown(s)||(kind!=146&&kind!=246){return nil,false};o:=s.sourceInitialState
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k{return nil,false}
 // Original retryLevel field ordinal46 explicitly supplied; all
 // other fields are original generated defaults and fresh derived vals.
 return sourceMethodNestedCopyWithRetry(s,old,o.heap,o.store,kind,retry,w)
}
func sourceWorkerTryOrFailWithResult[R any](s *State,v *WorkerVerifierImpl,action func(*State,*WorkerVerifierImpl,func(*State,R,*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool),q func(*State,R,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerTryOrFailWitness)(VerificationResult,bool){
 if !w.known(v)||!sourceMethodExecutionStateKnown(s)||action==nil||q==nil{return nil,false}
 localSuccess:=false
 // Actual original v.decider.pcs.mark(), not decider wrapper.
 d,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 mark,k:=sourcePathStackMark(pcs,w.mark);if !k{return nil,false}
 retry:=s.sourceInitialState.retryLevel
 next,k:=sourceWorkerRetryCopy(s,retry+1,146,w.state);if !k{return nil,false}
 result,k:=action(next,v,func(s1 *State,r R,v1 *WorkerVerifierImpl)(VerificationResult,bool){
  localSuccess=true
  copy,k:=sourceWorkerRetryCopy(s1,s.sourceInitialState.retryLevel,246,w.state);if !k{return nil,false}
  return q(copy,r,v1)
 });if !k{return nil,false}
 if _,k:=sourceSiliconResultFields(result);!k{return nil,false}
 // Original short-circuit successful action / independent isFatal.
 // Original selected retry alternative with concrete Minimal owner.
 if localSuccess{return result,true};if !result.IsFatal(){return result,true}
 return sourceWorkerRetryAfterFailure(s,v,mark,action,q,w,w.retry)
}
func sourceWorkerTryOrFail0(s *State,v *WorkerVerifierImpl,action func(*State,*WorkerVerifierImpl,func(*State,*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool),q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerTryOrFailWitness)(VerificationResult,bool){
 if action==nil||q==nil{return nil,false}
 return sourceWorkerTryOrFailWithResult(s,v,func(s1 *State,v1 *WorkerVerifierImpl,qs func(*State,*struct{},*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  return action(s1,v1,func(s2 *State,v2 *WorkerVerifierImpl)(VerificationResult,bool){return qs(s2,nil,v2)})
 },func(s2 *State,_ *struct{},v2 *WorkerVerifierImpl)(VerificationResult,bool){return q(s2,v2)},w)
}
type sourceWorkerTryPair struct{heap *ListBackedHeap;snap sourceoption.Option[Term]}
func sourceWorkerTryOrFail2(s *State,v *WorkerVerifierImpl,action func(*State,*WorkerVerifierImpl,func(*State,*ListBackedHeap,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool),q func(*State,*ListBackedHeap,sourceoption.Option[Term],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerTryOrFailWitness)(VerificationResult,bool){
 if action==nil||q==nil{return nil,false}
 return sourceWorkerTryOrFailWithResult(s,v,func(s1 *State,v1 *WorkerVerifierImpl,qs func(*State,*sourceWorkerTryPair,*WorkerVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  return action(s1,v1,func(s2 *State,h *ListBackedHeap,snap sourceoption.Option[Term],v2 *WorkerVerifierImpl)(VerificationResult,bool){return qs(s2,&sourceWorkerTryPair{heap:h,snap:snap},v2)})
 },func(s2 *State,r *sourceWorkerTryPair,v2 *WorkerVerifierImpl)(VerificationResult,bool){if r==nil{return nil,false};return q(s2,r.heap,r.snap,v2)},w)
}
