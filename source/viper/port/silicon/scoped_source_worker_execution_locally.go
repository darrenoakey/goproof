// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// ExecutionFlowController.scala49–98 selected actual WorkerVerifier
// locally and locallyWithResult, same original scope transitions.
package silicon
import "gobra-direct/viper/deps/sourceoption"
type sourceWorkerExecutionLocallyWitness struct{
 self *sourceWorkerExecutionLocallyWitness
 worker *WorkerVerifierImpl
 scopes *sourceDeciderScopeWitness
 predefIdentity,successModule func()bool
}
func(w *sourceWorkerExecutionLocallyWitness)known(v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&w.worker==v&&v!=nil&&sourceWorkerVerifierKnown(&v.WorkerVerifierBase)&&w.scopes!=nil&&w.predefIdentity!=nil&&w.successModule!=nil}
func sourceWorkerExecutionLocallyWithResult(s *State,v *WorkerVerifierImpl,block func(*State,*WorkerVerifierImpl,func(VerificationResult)(VerificationResult,bool))(VerificationResult,bool),q func(VerificationResult)(VerificationResult,bool),w *sourceWorkerExecutionLocallyWitness)(VerificationResult,bool){
 if !w.known(v)||!sourceMethodExecutionStateKnown(s)||block==nil||q==nil{return nil,false}
 opt:=sourceoption.None[VerificationResult]()
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=w.scopes.decider||!sourceDeciderPushScope(d,w.scopes){return nil,false}
 result,k:=block(s,v,func(data VerificationResult)(VerificationResult,bool){
  // Original assert empty before retained fresh Some and independent
  // Success module; selected normal single continuation.
  if !opt.IsEmpty(){return nil,false}
  if _,k:=sourceSiliconResultFields(data);!k{return nil,false}
  opt=sourceoption.Some(data)
  if !w.successModule(){return nil,false};return sourceNewSiliconSuccess()
 });if !k{return nil,false}
 // Original normal route only, not a finally.
 d,k=v.Decider().(*DefaultDeciderT);if !k||d!=w.scopes.decider||!sourceDeciderPopScope(d,w.scopes){return nil,false}
 if _,k:=sourceSiliconResultFields(result);!k{return nil,false}
 if _,fatal:=result.(FatalResult);fatal{return result,true}
 if _,nonfatal:=result.(NonFatalResult);!nonfatal{return nil,false}
 if opt.IsEmpty(){return result,true}
 return sourceSiliconResultAnd(result,func()(VerificationResult,bool){return q(opt.Get())})
}
func sourceWorkerExecutionLocally(s *State,v *WorkerVerifierImpl,block func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerExecutionLocallyWitness)(VerificationResult,bool){
 if !w.known(v)||block==nil{return nil,false}
 actual:=func(st *State,ver *WorkerVerifierImpl,ql func(VerificationResult)(VerificationResult,bool))(VerificationResult,bool){
  r,k:=block(st,ver);if !k{return nil,false};return ql(r)
 }
 if !w.predefIdentity(){return nil,false}
 return sourceWorkerExecutionLocallyWithResult(s,v,actual,func(r VerificationResult)(VerificationResult,bool){return r,true},w)
}
