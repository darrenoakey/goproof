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
 if !sourceRecordFailedAssert(s,v,t,sourceoption.None[silver.Exp](),newExp,infos,w.create,root.assert.assume,w.smoke,w.smokeDefault){return nil,false}
 // Original retryLevel==0 && independent reportFurtherErrors.
 if s.sourceInitialState.retryLevel==0{
  further,k:=sourceWorkerReportFurtherErrors(v,w.create);if !k{return nil,false}
  if further{always,k:=w.combineDefault(failure);if !k||always{return nil,false};return sourceSiliconResultCombine(failure,func()(VerificationResult,bool){return qs(s,v)},always)}
 }
 return failure,true
}

// Original SymbolicExecutionRules.recordFailedAssertion and
// Decider.handleFailedAssertion selected actual optional assumption.
func sourceRecordFailedAssert(s *State,v *WorkerVerifierImpl,t Term,e,newExp sourceoption.Option[silver.Exp],infos *NoopAnalysisInfosT,create *sourceCreateAssertFailureWitness,assume *sourceDeciderAssumeWitness,smoke *sourceDeciderSmokeWitness,smokeDefault func(*DefaultDeciderT)(bool,bool))bool{
 if !sourceMethodExecutionStateKnown(s)||!sourcePathNonGlobalTermKnown(t)||!e.Known()||!e.IsEmpty()||!newExp.Known()||!newExp.IsEmpty(){return false}
 if s.sourceInitialState.retryLevel!=0{return true}
 d,k:=v.Decider().(*DefaultDeciderT);if !k{return false}
 further,k:=sourceWorkerReportFurtherErrors(v,create);if !k{return false}
 if further{
  // Original failedAssertionInfos identity then assume, same source.
  if !sourceDeciderAssumeExpNone(d,t,e,newExp,infos,assume){return false}
  // Independent original stable False module, then omitted default
  // isAssert=false for actual checkSmoke if matched.
  falsity,k:=sourceBooleanLiteralAccess(false,assume.bools);if !k{return false}
  same,k:=sourceTermKeyEqual(falsity,t,assume.pairAuthority.terms);if !k{return false}
  if same{if smokeDefault==nil{return false};isAssert,k:=smokeDefault(d);if !k||isAssert{return false};if _,k:=sourceDeciderCheckSmoke(d,infos,false,smoke);!k{return false}}
 }
 return true
}
