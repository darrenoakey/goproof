// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon.scala185–238 selected normal executor result.
package silicon
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceSiliconVerifierCallable struct{
 self *sourceSiliconVerifierCallable
 silicon *Silicon;program *silver.Program
 cfgs sourcewriterlist.List[*silver.SilverCfg]
 inputFile sourceoption.Option[string]
 run *sourceSiliconRunEffects
}
func(c *sourceSiliconVerifierCallable)call()(sourcewriterlist.List[*Failure],bool){
 if c==nil||c.self!=c{return sourcewriterlist.List[*Failure]{},false}
 return sourceSiliconRunVerifier(c.silicon,c.program,c.cfgs,c.inputFile,c.run)
}
// Technical native completion carrier: actual normal return OR actual
// thrown Java object. Not a source Tuple or synthetic exception.
type sourceSiliconFutureReturn struct{failures sourcewriterlist.List[*Failure];thrown any}
type sourceSiliconExecutorEffects struct{
 self *sourceSiliconExecutorEffects
 silicon *Silicon
 prefix *sourceSiliconVerifyPrefixEffects
 newSingleThreadExecutor func()(any,bool)
 submit func(any,*sourceSiliconVerifierCallable)(any,bool)
 timeoutOption func(*Config)(sourceoption.Option[int32],bool)
 timeoutApply func(*Config)(int32,bool)
 get func(any)(sourceSiliconFutureReturn,bool)
 getTimed func(any,int64,*scallop.SourceTimeUnit)(sourceSiliconFutureReturn,bool)
 isTimeoutException func(any)(bool,bool)
 exceptionClass *sourceReportingExceptionClassWitness
 disableCatchingExceptions func(*Config)(bool,bool)
 assertVerified func(*Config)bool
 debugException func(*logging.Logger,string,*sourceJavaThrowable)bool
 closeSymbExLog func(SymbExLogger[MemberSymbExLogger])bool
 ideModeAdvanced func(*Config)(bool,bool)
 traceLogsToSeq func(SymbExLogger[MemberSymbExLogger])(sourcewriterlist.List[any],bool)
 report func(silver.Reporter,silver.Message)bool
 shutdown func(any)bool
 shutdownNow func(any)bool
}
func(w *sourceSiliconExecutorEffects)known(x *Silicon)bool{return w!=nil&&w.self==w&&w.silicon==x&&w.prefix.known(x)&&w.newSingleThreadExecutor!=nil&&w.submit!=nil&&w.timeoutOption!=nil&&w.timeoutApply!=nil&&w.get!=nil&&w.getTimed!=nil&&w.isTimeoutException!=nil&&w.exceptionClass.known()&&w.disableCatchingExceptions!=nil&&w.assertVerified!=nil&&w.debugException!=nil&&w.closeSymbExLog!=nil&&w.ideModeAdvanced!=nil&&w.traceLogsToSeq!=nil&&w.report!=nil&&w.shutdown!=nil&&w.shutdownNow!=nil}
func sourceSiliconVerifySelected(x *Silicon,p *silver.Program,cfgs sourcewriterlist.List[*silver.SilverCfg],w *sourceSiliconExecutorEffects)(silver.VerificationResult,bool){
 if !w.known(x)||!cfgs.Known(){return nil,false}
 input,early,k:=sourceSiliconVerifyPrefix(x,p,w.prefix);if !k{return nil,false};if early!=nil{return early,true}
 // Original result: Option = None before actual Executor factory,
 // then fresh selected Callable and actual submit outside try.
 result:=sourceoption.None[silver.VerificationResult]()
 executor,k:=w.newSingleThreadExecutor();if !k||executor==nil{return nil,false}
 callable:=&sourceSiliconVerifierCallable{silicon:x,program:p,cfgs:cfgs,inputFile:input,run:w.prefix.run};callable.self=callable
 future,k:=w.submit(executor,callable);if !k||future==nil{return nil,false}
 // Original try/finally, selected actual normal future.get. Actual
 // selected TimeoutException and generic Exception Right paths with
 // actual callbacks; uncaught/rethrow and logger/trace witnesses held.
 // Technical false is not an invented Java exception or result.
 completed:=func()(known bool){
  defer func(){if !w.shutdown(executor){known=false;return};if !w.shutdownNow(executor){known=false}}()
  timeout,k:=w.timeoutOption(x.config_);if !k||!timeout.Known(){return false}
  value:=int32(0);if timeout.IsDefined(){value=timeout.Get()}
  var completion sourceSiliconFutureReturn
  if value==0{completion,k=w.get(future)}else{
   seconds,k2:=w.timeoutApply(x.config_);if !k2{return false}
   completion,k=w.getTimed(future,int64(seconds),scallop.SourceTimeUnitSeconds())
  }
  if !k{return false}
  if completion.thrown!=nil{
   if completion.failures.Known(){return false}
   // Original first catch pattern _: TimeoutException, actual JVM
   // class witness mandatory (other exception paths remain held).
   timeout,k:=w.isTimeoutException(completion.thrown);if !k{return false}
   if !timeout{
    failure,k:=sourceSiliconCatchOtherException(x,completion.thrown,w);if !k{return false}
    result=sourceoption.Some[silver.VerificationResult](failure);return true
   }
   log:=x.symbExLog_;if log==nil||!w.closeSymbExLog(log){return false}
   advanced,k:=w.ideModeAdvanced(x.config_);if !k{return false}
   if advanced{
    // Original reporter receiver before independent symbExLog.logs.toSeq,
    // then two canonical List() arguments and actual report constructor.
    reporter:=x.reporter;if reporter==nil{return false}
    log:=x.symbExLog_;if log==nil{return false}
    traces,k:=w.traceLogsToSeq(log);if !k||!traces.Known(){return false}
    axioms:=sourcewriterlist.Nil[any]();post:=sourcewriterlist.Nil[any]()
    report,k:=silver.ScopedSourceNewTimeoutExecutionTraceReport(traces,axioms,post);if !k||!w.report(reporter,report){return false}
   }
   seconds,k:=w.timeoutApply(x.config_);if !k{return false}
   failure,k:=silver.ScopedSourceSiliconTimeoutFailure(int64(seconds),"second(s)");if !k{return false}
   result=sourceoption.Some[silver.VerificationResult](failure);return true
  }
  failures:=completion.failures;if !failures.Known(){return false}
  // Original List[Failure] covariance, not a second map/allocation.
  all,k:=sourcewriterlist.CovariantView[*Failure,VerificationResult](failures);if !k{return false}
  condensed,k:=sourceSiliconCondenseToViperResult(all);if !k{return false}
  result=sourceoption.Some(condensed);return true
 }()
 if !completed||result.IsEmpty(){return nil,false}
 return result.Get(),true
}
func sourceSiliconVerifySelectedDefaultCfgs(x *Silicon,p *silver.Program,w *sourceSiliconExecutorEffects)(silver.VerificationResult,bool){
 return sourceSiliconVerifySelected(x,p,sourceSiliconVerifyDefaultCfgs(),w)
}
