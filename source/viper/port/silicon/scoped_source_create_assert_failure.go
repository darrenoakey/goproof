// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// SymbolicExecutionRules.scala68–145 actual selected AssertFailed
// no counterexample/reason unknown/branch reporting/debug, normal
// retained Worker owner and actual errorsReported atomic.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceCreateAssertFailureWitness struct{
 self *sourceCreateAssertFailureWitness;worker *WorkerVerifierImpl
 config func()(*Config,bool)
 blockMessages,reportReason,counterexample,branchReporting,debug func(*Config)(bool,bool)
 numberErrors func(*Config)(int32,bool)
 atomicGet func(any)(int32,bool)
 atomicIncrement func(any)(int32,bool)
 expectedClassTag func()bool
 seqModule,seqEmptyVarargs,contextModule,contextClass,failureModule func()bool
 seqSingleton func(silver.FailureContext)bool
}
func(w *sourceCreateAssertFailureWitness)known(v *WorkerVerifierImpl)bool{return w!=nil&&w.self==w&&w.worker==v&&v!=nil&&sourceWorkerVerifierKnown(&v.WorkerVerifierBase)&&w.config!=nil&&w.blockMessages!=nil&&w.reportReason!=nil&&w.counterexample!=nil&&w.branchReporting!=nil&&w.debug!=nil&&w.numberErrors!=nil&&w.atomicGet!=nil&&w.atomicIncrement!=nil&&w.expectedClassTag!=nil&&w.seqModule!=nil&&w.seqEmptyVarargs!=nil&&w.contextModule!=nil&&w.contextClass!=nil&&w.failureModule!=nil&&w.seqSingleton!=nil}
func sourceCreateAssertFailureConfig(v *WorkerVerifierImpl,w *sourceCreateAssertFailureWitness)(*Config,bool){c,k:=w.config();return c,k&&c!=nil&&c==v.sourceBase.config}
func sourceWorkerReportFurtherErrors(v *WorkerVerifierImpl,w *sourceCreateAssertFailureWitness)(bool,bool){
 if !w.known(v){return false,false}
 // Original first current Config.numberOfErrorsToReport before
 // actual errorsReportedSoFar.get, then || independent next Config.
 c,k:=sourceCreateAssertFailureConfig(v,w);if !k{return false,false}
 limit,k:=w.numberErrors(c);if !k{return false,false}
 count,k:=w.atomicGet(v.sourceBase.atomic);if !k{return false,false}
 if limit>count{return true,true}
 c,k=sourceCreateAssertFailureConfig(v,w);if !k{return false,false}
 limit,k=w.numberErrors(c);return limit==0,k
}
func sourceCreateAssertFailure(v *WorkerVerifierImpl,s *State,ve *silver.AssertFailed,failedAssert Term,failedExp sourceoption.Option[DebugExp],generateNewModel bool,w *sourceCreateAssertFailureWitness)(*Failure,bool){
 if !w.known(v)||!sourceMethodExecutionStateKnown(s)||!silver.ScopedSourceSiliconVerifierErrorKnown(ve)||!sourcePathNonGlobalTermKnown(failedAssert)||!failedExp.Known()||!failedExp.IsEmpty(){return nil,false}
 // Original retryLevel==0 && !ve.isExpected. Only then block messages
 // and actual retained atomic increment, discarded result.
 if s.sourceInitialState.retryLevel==0{
  expected,k:=silver.ScopedSourceSiliconAssertExpected(ve,w.expectedClassTag);if !k{return nil,false}
  if !expected{
   c,k:=sourceCreateAssertFailureConfig(v,w);if !k{return nil,false};messages,k:=w.blockMessages(c);if !k||messages{return nil,false}
   if _,k:=w.atomicIncrement(v.sourceBase.atomic);!k{return nil,false}
  }
 }
 // Original var ceTrafo=None; actual AssertFailed cannot match
 // ErrorWrapperWithExampleTransformer; res remains same source owner.
 ceTrafo:=sourceoption.None[any]();_=ceTrafo
 res:=ve
 // Original first independent config reportReasonUnknown and ||
 // counterexample.toOption.isDefined; both false means model branch
 // unentered even if generateNewModel true.
 c,k:=sourceCreateAssertFailureConfig(v,w);if !k{return nil,false}
 reason,k:=w.reportReason(c);if !k||reason{return nil,false}
 c,k=sourceCreateAssertFailureConfig(v,w);if !k{return nil,false};counter,k:=w.counterexample(c);if !k||counter{return nil,false}
 _=generateNewModel
 // Original independent counterexample branch.
 c,k=sourceCreateAssertFailureConfig(v,w);if !k{return nil,false};counter,k=w.counterexample(c);if !k||counter{return nil,false}
 ce:=sourceoption.None[silver.Counterexample]()
 // Original independent reasonUnknown option.
 c,k=sourceCreateAssertFailureConfig(v,w);if !k{return nil,false};reason,k=w.reportReason(c);if !k||reason{return nil,false}
 unknown:=sourceoption.None[string]()
 c,k=sourceCreateAssertFailureConfig(v,w);if !k{return nil,false}
 branch,k:=w.branchReporting(c);if !k||branch||!w.seqModule()||!w.seqEmptyVarargs(){return nil,false}
 conditions:=sourcewriterlist.Nil[silver.Exp]()
 c,k=sourceCreateAssertFailureConfig(v,w);if !k{return nil,false};debug,k:=w.debug(c);if !k||debug{return nil,false}
 // Original res.failureContexts setter RHS Seq receiver before
 // SiliconFailureContext receiver/args then fresh singleton Seq.
 if !w.seqModule()||!w.contextModule()||!w.contextClass(){return nil,false}
 context,k:=sourceNewSiliconEmptyFailureContext(conditions,ce,unknown);if !k||!w.seqSingleton(context){return nil,false}
 contexts:=sourcewriterlist.Literal[silver.FailureContext](context)
 if !silver.ScopedSourceSiliconSetAssertFailureContexts(res,contexts)||!w.failureModule(){return nil,false}
 // Original Failure companion before actual v.reportFurtherErrors.
 further,k:=sourceWorkerReportFurtherErrors(v,w);if !k{return nil,false}
 return sourceNewSiliconFailure(res,further)
}
