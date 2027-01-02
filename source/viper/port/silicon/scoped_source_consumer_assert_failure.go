// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala455–470 original selected assertion failure from
// actual AssertFailed partial on normal Boolean expression.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceConsumerAssertFailureWitness struct{
 self *sourceConsumerAssertFailureWitness
 root *sourceConsumerEvalAssertWitness
 reasonModule,reasonClass func()bool
 create *sourceCreateAssertFailureWitness
 smoke *sourceDeciderSmokeWitness
 smokeDefault func(*DefaultDeciderT)(bool,bool)
 combineDefault func(VerificationResult)(bool,bool)
}
func(w *sourceConsumerAssertFailureWitness)known(x *ConsumerT,v *WorkerVerifierImpl,root *sourceConsumerEvalAssertWitness)bool{return w!=nil&&w.self==w&&w.root==root&&root.failure==w&&root.known(x,v)&&w.reasonModule!=nil&&w.reasonClass!=nil&&w.create.known(v)&&w.smoke!=nil&&w.smokeDefault!=nil&&w.combineDefault!=nil}
func sourceConsumerAssertFailure(x *ConsumerT,s *State,t Term,e silver.Exp,newExp sourceoption.Option[silver.Exp],pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,qs func(*State,*WorkerVerifierImpl)(VerificationResult,bool),root *sourceConsumerEvalAssertWitness,w *sourceConsumerAssertFailureWitness)(VerificationResult,bool){
 if !w.known(x,v,root)||!sourceMethodExecutionStateKnown(s)||!sourcePathNonGlobalTermKnown(t)||!sourceMethodBooleanContractKnown(e)||!newExp.Known()||!newExp.IsEmpty()||!silver.ScopedSourceAssertFailedPartialKnown(pve)||qs==nil{return nil,false}
 // Original pve.dueTo(AssertionFalse(e)); actual reason companion
 // and fresh class then qualified retained partial f(reason).
 reason,k:=silver.ScopedSourceNewAssertionFalse(e,w.reasonModule,w.reasonClass);if !k{return nil,false}
 err,k:=silver.ScopedSourceAssertFailedPartialDueTo(pve,reason);if !k{return nil,false}
 // Original createFailure overload independent Option.when(debugOn)
 // body defers DebugExp construction and generateNewModel=false.
 if !root.optionModule(){return nil,false};debug,k:=sourceConsumerDebug(x,root.module);if !k||debug{return nil,false}
 failure,k:=sourceCreateAssertFailure(v,s,err,t,sourceoption.None[DebugExp](),false,w.create);if !k{return nil,false}
 // Original recordFailedAssertion argument Option.when(debugOn),
 // then actual retryLevel guard before decider and reportFurther.
 if !root.optionModule(){return nil,false};debug,k=sourceConsumerDebug(x,root.module);if !k||debug{return nil,false}
 if s.sourceInitialState.retryLevel==0{
  d,k:=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
  further,k:=sourceWorkerReportFurtherErrors(v,w.create);if !k{return nil,false}
  if further{
   // Original failedAssertionInfos identity, selected assumption.
   if !sourceDeciderAssumeExpNone(d,t,sourceoption.None[silver.Exp](),newExp,infos,root.assert.assume){return nil,false}
   // Original independent stable False module pattern; when matched
   // actual checkSmoke omitted isAssert default false.
   falsity,k:=sourceBooleanLiteralAccess(false,root.assert.assume.bools);if !k{return nil,false}
   same,k:=sourceTermKeyEqual(falsity,t,root.assert.assume.pairAuthority.terms);if !k{return nil,false}
   if same{isAssert,k:=w.smokeDefault(d);if !k||isAssert{return nil,false};if _,k:=sourceDeciderCheckSmoke(d,infos,false,w.smoke);!k{return nil,false}}
  }
 }
 // Original retryLevel==0 && independent reportFurtherErrors.
 if s.sourceInitialState.retryLevel==0{
  further,k:=sourceWorkerReportFurtherErrors(v,w.create);if !k{return nil,false}
  if further{always,k:=w.combineDefault(failure);if !k||always{return nil,false};return sourceSiliconResultCombine(failure,func()(VerificationResult,bool){return qs(s,v)},always)}
 }
 return failure,true
}
