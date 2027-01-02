// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// ExecutionFlowController.scala102–178 selected actual Main first
// successful tryOrFail, generated retryLevel State.copy defaults.
package silicon
import "gobra-direct/viper/deps/sourceoption"
type sourceFunctionTryOrFailWitness struct{
 self *sourceFunctionTryOrFailWitness
 main *DefaultMainVerifierImpl
 mark *sourcePathStackMarkWitness
 state *sourceSpecificationStateWitness
}
func(w *sourceFunctionTryOrFailWitness)known(v *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==v&&v!=nil&&sourceMainVerifierKnown(&v.DefaultMainVerifierBase)&&w.mark!=nil&&w.state.known()}
func sourceFunctionTryOrFailWithResult[R any](s *State,v *DefaultMainVerifierImpl,action func(*State,*DefaultMainVerifierImpl,func(*State,R,*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool),q func(*State,R,*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionTryOrFailWitness)(VerificationResult,bool){
 if !w.known(v)||!sourceSpecificationStateKnown(s)||s.sourceInitialState.specification.w!=w.state||action==nil||q==nil{return nil,false}
 localSuccess:=false
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider||!sourceDefaultDeciderKnown(d){return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 mark,k:=sourcePathStackMark(pcs,w.mark);if !k{return nil,false}
 _=mark // captured for original retry alternative, selected path held
 retry:=s.sourceInitialState.retryLevel
 next,k:=sourceFunctionCopyWithRetry(s,s,146,int32(uint32(retry)+1),w.state);if !k{return nil,false}
 result,k:=action(next,v,func(s1 *State,r R,v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  localSuccess=true
  copied,k:=sourceFunctionCopyWithRetry(s1,s,246,s.sourceInitialState.retryLevel,w.state);if !k{return nil,false}
  return q(copied,r,v1)
 });if !k{return nil,false}
 if _,k:=sourceSiliconResultFields(result);!k{return nil,false}
 // Original localSuccess || !firstActionResult.isFatal, independent
 // virtual getter only if first action never reached Q.
 if localSuccess{return result,true};if !result.IsFatal(){return result,true}
 return nil,false // actual retry/consolidation alternative held
}
func sourceFunctionTryOrFail0(s *State,v *DefaultMainVerifierImpl,action func(*State,*DefaultMainVerifierImpl,func(*State,*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool),q func(*State,*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionTryOrFailWitness)(VerificationResult,bool){
 if action==nil||q==nil{return nil,false}
 return sourceFunctionTryOrFailWithResult(s,v,func(s1 *State,v1 *DefaultMainVerifierImpl,qs func(*State,*struct{},*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  return action(s1,v1,func(s2 *State,v2 *DefaultMainVerifierImpl)(VerificationResult,bool){return qs(s2,nil,v2)})
 },func(s2 *State,_ *struct{},v2 *DefaultMainVerifierImpl)(VerificationResult,bool){return q(s2,v2)},w)
}
type sourceFunctionTryPair struct{heap *ListBackedHeap;snap sourceoption.Option[Term]}
func sourceFunctionTryOrFail2(s *State,v *DefaultMainVerifierImpl,action func(*State,*DefaultMainVerifierImpl,func(*State,*ListBackedHeap,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool),q func(*State,*ListBackedHeap,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionTryOrFailWitness)(VerificationResult,bool){
 if action==nil||q==nil{return nil,false}
 return sourceFunctionTryOrFailWithResult(s,v,func(s1 *State,v1 *DefaultMainVerifierImpl,qs func(*State,*sourceFunctionTryPair,*DefaultMainVerifierImpl)(VerificationResult,bool))(VerificationResult,bool){
  return action(s1,v1,func(s2 *State,h *ListBackedHeap,snap sourceoption.Option[Term],v2 *DefaultMainVerifierImpl)(VerificationResult,bool){return qs(s2,&sourceFunctionTryPair{heap:h,snap:snap},v2)})
 },func(s2 *State,r *sourceFunctionTryPair,v2 *DefaultMainVerifierImpl)(VerificationResult,bool){if r==nil{return nil,false};return q(s2,r.heap,r.snap,v2)},w)
}
