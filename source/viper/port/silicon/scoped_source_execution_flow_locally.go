// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ExecutionFlowController.scala49–98 selected normal locally
// and locallyWithResult[VerificationResult]. Source scope effects required.
package silicon
import "gobra-direct/viper/deps/sourceoption"
type sourceExecutionLocallyWitness struct{
 self *sourceExecutionLocallyWitness
 verifier *DefaultMainVerifierImpl
 scopes *sourceDeciderScopeWitness
 predefIdentity func()bool
 successModule func()bool
}
func(w *sourceExecutionLocallyWitness)known(v *DefaultMainVerifierImpl)bool{
 return w!=nil&&w.self==w&&w.verifier==v&&v!=nil&&sourceMainVerifierKnown(&v.DefaultMainVerifierBase)&&w.scopes!=nil&&w.predefIdentity!=nil&&w.successModule!=nil
}
func sourceExecutionLocallyWithResult(s *State,v *DefaultMainVerifierImpl,block func(*State,*DefaultMainVerifierImpl,func(VerificationResult)(VerificationResult,bool))(VerificationResult,bool),q func(VerificationResult)(VerificationResult,bool),w *sourceExecutionLocallyWitness)(VerificationResult,bool){
 if !w.known(v)||!sourceSpecificationStateKnown(s)||block==nil||q==nil{return nil,false}
 opt:=sourceoption.None[VerificationResult]()
 // Original independent v.decider receiver before pushScope.
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=w.scopes.decider||!sourceDeciderPushScope(d,w.scopes){return nil,false}
 blockResult,k:=block(s,v,func(blockData VerificationResult)(VerificationResult,bool){
  // Original Predef.assert(optBlockData.isEmpty, by-name diagnostic).
  if !opt.IsEmpty(){return nil,false}
  if _,k:=sourceSiliconResultFields(blockData);!k{return nil,false}
  opt=sourceoption.Some(blockData)
  if !w.successModule(){return nil,false};r,k:=sourceNewSiliconSuccess();return r,k
 });if !k{return nil,false}
 // Original no finally; only normal completion reaches independent
 // v.decider.popScope before the actual result class match.
 d,k=v.Decider().(*DefaultDeciderT);if !k||d!=w.scopes.decider||!sourceDeciderPopScope(d,w.scopes){return nil,false}
 if _,k:=sourceSiliconResultFields(blockResult);!k{return nil,false}
 if _,fatal:=blockResult.(FatalResult);fatal{return blockResult,true}
 if _,nonfatal:=blockResult.(NonFatalResult);!nonfatal{return nil,false}
 if opt.IsEmpty(){return blockResult,true}
 return sourceSiliconResultAnd(blockResult,func()(VerificationResult,bool){return q(opt.Get())})
}
func sourceExecutionLocally(s *State,v *DefaultMainVerifierImpl,block func(*State,*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceExecutionLocallyWitness)(VerificationResult,bool){
 if !w.known(v)||block==nil{return nil,false}
 // Original actual block eta/closure before Predef.identity argument.
 actual:=func(st *State,ver *DefaultMainVerifierImpl,ql func(VerificationResult)(VerificationResult,bool))(VerificationResult,bool){
  r,k:=block(st,ver);if !k{return nil,false};return ql(r)
 }
 if !w.predefIdentity(){return nil,false}
 return sourceExecutionLocallyWithResult(s,v,actual,func(r VerificationResult)(VerificationResult,bool){return r,true},w)
}
