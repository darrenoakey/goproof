// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected VerificationPoolManager teardown attempt sequence.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/logging")
type sourceVerificationPoolStopEffects struct{
 self *sourceVerificationPoolStopEffects;pool *DefaultVerificationPoolManager
 // Actual exception boundary: may return actual thrown Throwable only
 // when supplied step did not return; technical false is not Exception.
 attempt func(func()bool)(sourceoption.Option[*sourceJavaThrowable],bool)
 isException,isInterrupted func(*sourceJavaThrowable)(bool,bool)
 shutdown func(any)bool
 seconds func()(any,bool)
 awaitTermination func(any,int64,any)(bool,bool)
 closePool func(any)bool
 currentThread func()(any,bool)
 interrupt func(any)bool
 warn func(*logging.Logger,string,*sourceJavaThrowable)bool
 rethrow func(*sourceJavaThrowable)
}
func(w *sourceVerificationPoolStopEffects)known(x *DefaultVerificationPoolManager)bool{
 return w!=nil&&w.self==w&&w.pool==x&&w.attempt!=nil&&w.isException!=nil&&w.isInterrupted!=nil&&w.shutdown!=nil&&w.seconds!=nil&&w.awaitTermination!=nil&&w.closePool!=nil&&w.currentThread!=nil&&w.interrupt!=nil&&w.warn!=nil&&w.rethrow!=nil
}
func sourceVerificationPoolBindStop(x *DefaultVerificationPoolManager,w *sourceVerificationPoolStopEffects)bool{
 if !sourceVerificationPoolKnown(x)||!w.known(x)||x.sourcePool.stop!=nil{return false};x.sourcePool.stop=w;return true
}
func sourceVerificationPoolStop(x *DefaultVerificationPoolManager)bool{
 if !sourceVerificationPoolKnown(x){return false};o:=x.sourcePool;w:=o.stop
 if !w.known(x)||o.stopped{return false}
 first:=sourceoption.None[*sourceJavaThrowable]()
 // Original attempt each step independently, catch only actual Exception
 // and preserve the first, continuing later teardown steps.
 attempt:=func(step func()bool)bool{
  calls:=0;returned:=false;ok:=false
  thrown,k:=w.attempt(func()bool{calls++;if calls!=1{return false};ok=step();returned=true;return ok})
  if !k||calls!=1||!thrown.Known(){return false}
  if thrown.IsEmpty(){return returned&&ok}
  if returned{return false}
  actual:=thrown.Get();if !actual.known(){return false}
  exception,k:=w.isException(actual);if !k{return false}
  if !exception{w.rethrow(actual);return false}
  if first.IsEmpty(){first=sourceoption.Some(actual)}
  return true
 }
 if o.workers.Known(){
  // Original fitting Vector.foreach worker.stop within each attempt.
  workers:=o.workers;for i:=0;i<workers.Len();i++{worker,k:=workers.At(i);if !k||worker==nil{return false}
   if !attempt(func()bool{return sourceWorkerVerifierLifecycle(&worker.WorkerVerifierBase,"Stop")}){return false}
  }
  if !attempt(func()bool{return w.shutdown(o.threadPool)}){return false}
  if !attempt(func()bool{
   receiver:=o.threadPool
   seconds,k:=w.seconds();if !k||seconds==nil{return false}
   _,k=w.awaitTermination(receiver,10,seconds);return k
  }){return false}
 }
 if o.pool!=nil{if !attempt(func()bool{return w.closePool(o.pool)}){return false}}
 // Original firstFailure.foreach dispatch InterruptedException.
 if first.IsDefined(){
  e:=first.Get();interrupt,k:=w.isInterrupted(e);if !k{return false}
  if interrupt{
   thread,k:=w.currentThread();if !k||thread==nil||!w.interrupt(thread){return false}
   logger:=o.main.Logger();if logger==nil||!w.warn(logger,"interrupted while tearing down the verifier pool",e){return false}
  }else{w.rethrow(e);return false}
 }
 o.stopped=true;return true
}
