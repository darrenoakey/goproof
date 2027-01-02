// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala553–557 original failed assert false on selected
// no-model/debug route and actual source failure/reporting helpers.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceExecutorFalseFailureWitness struct{
 self *sourceExecutorFalseFailureWitness
 root *sourceExecutorAssertFalseWitness
 reasonModule,reasonClass,optionModule func()bool
 bools *sourceBooleanLiteralWitness
 create *sourceCreateAssertFailureWitness
 assume *sourceDeciderAssumeWitness
 smokeDefault func(*DefaultDeciderT)(bool,bool)
 combineDefault func(VerificationResult)(bool,bool)
}
func(w *sourceExecutorFalseFailureWitness)known(v *WorkerVerifierImpl,root *sourceExecutorAssertFalseWitness)bool{return w!=nil&&w.self==w&&w.root==root&&root.failure==w&&w.reasonModule!=nil&&w.reasonClass!=nil&&w.optionModule!=nil&&w.bools.known()&&w.create.known(v)&&w.assume!=nil&&w.smokeDefault!=nil&&w.combineDefault!=nil}
func sourceExecutorAssertFalseFailure(x *ExecutorT,s *State,stmt *silver.Assert,a *silver.FalseLit,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,qs func(*State,*WorkerVerifierImpl)(VerificationResult,bool),root *sourceExecutorAssertWitness,outer *sourceExecutorAssertFalseWitness,w *sourceExecutorFalseFailureWitness)(VerificationResult,bool){
 if !w.known(v,outer)||!sourceMethodExecutionStateKnown(s)||!root.statementKnown(stmt)||!sourceMethodBooleanExpressionKnown(a)||qs==nil{return nil,false}
 // Original AssertFailed outer errors receiver then partial closure
 // and original dueTo AssertionFalse(a) actual fresh case.
 if !root.failedModule(){return nil,false}
 pve,k:=sourceExecutorAssertPartial(stmt,root);if !k||!silver.ScopedSourceAssertFailedPartialKnown(pve){return nil,false}
 reason,k:=silver.ScopedSourceNewAssertionFalse(a,w.reasonModule,w.reasonClass);if !k{return nil,false}
 err,k:=silver.ScopedSourceAssertFailedPartialDueTo(pve,reason);if !k{return nil,false}
 // Original createFailure argument stable False, generateNewModel
 // true, Option.when(debugOn)(a) selected false; independent overload
 // Option.when(debugOn)(DebugExp.createInstance(...)).
 falsity,k:=sourceBooleanLiteralAccess(false,w.bools);if !k||!w.optionModule(){return nil,false}
 debug,k:=sourceExecutorDebugKnown(x,v,root.executor,root.config,root.debug);if !k||debug||!w.optionModule(){return nil,false}
 debug,k=sourceExecutorDebugKnown(x,v,root.executor,root.config,root.debug);if !k||debug{return nil,false}
 failure,k:=sourceCreateAssertFailure(v,s,err,falsity,sourceoption.None[DebugExp](),true,w.create);if !k{return nil,false}
 // Original recordFailedFalseAssertion independent Option.when
 // debug false, then stable False when invoking recordFailedAssertion.
 if !w.optionModule(){return nil,false};debug,k=sourceExecutorDebugKnown(x,v,root.executor,root.config,root.debug);if !k||debug{return nil,false}
 falsity,k=sourceBooleanLiteralAccess(false,w.bools);if !k{return nil,false}
 none:=sourceoption.None[silver.Exp]()
 if !sourceRecordFailedAssert(s,v,falsity,none,none,infos,w.create,w.assume,outer.smoke,w.smokeDefault){return nil,false}
 if s.sourceInitialState.retryLevel==0{
  further,k:=sourceWorkerReportFurtherErrors(v,w.create);if !k{return nil,false}
  if further{always,k:=w.combineDefault(failure);if !k||always{return nil,false};return sourceSiliconResultCombine(failure,func()(VerificationResult,bool){return qs(s,v)},always)}
 }
 return failure,true
}
