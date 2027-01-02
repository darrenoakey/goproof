// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original VerificationResult.scala145–151; Scala ArrayOps.tail/head.
package silicon
import "gobra-direct/viper/silver"
type sourceReportingAbortedEffects struct{
 self *sourceReportingAbortedEffects
 stack *sourceJavaStackTraceNative
 printStackTrace func(*sourceJavaThrowable)bool
}
func(w *sourceReportingAbortedEffects)known(cause *sourceJavaThrowable)bool{return w!=nil&&w.self==w&&cause.known()&&w.stack.known()&&w.stack.throwableNative==cause.native&&w.printStackTrace!=nil}
func sourceJavaStackTraceTail(a *sourceJavaStackTraceArray)(*sourceJavaStackTraceArray,bool){
 if !a.known()||len(a.elements)==0{return nil,false}
 // Original tail→slice(1,length), positive copyOfRange or fresh empty
 // logical array. Source physical Java array copying held.
 out:=&sourceJavaStackTraceArray{elements:make([]*sourceJavaStackTraceElement,len(a.elements)-1)};out.self=out
 copy(out.elements,a.elements[1:]);return out,true
}
func sourceReportingAbortedFailure(cause *sourceJavaThrowable,w *sourceReportingAbortedEffects)(*silver.Failure,bool){
 if !w.known(cause){return nil,false}
 return silver.ScopedSourceNewAbortedFailure(cause,func()(string,bool){
  // Original first interpolation cause.toString(), then actual
  // printStackTrace(), then independent getStackTrace.tail.head.toString.
  text,k:=cause.toString();if !k{return "",false}
  if !w.printStackTrace(cause){return "",false}
  trace,k:=cause.getStackTrace(w.stack);if !k{return "",false}
  tail,k:=sourceJavaStackTraceTail(trace);if !k||len(tail.elements)==0{return "",false}
  head,k:=tail.elements[0].toString();if !k{return "",false}
  return "Verification aborted exceptionally ("+text+", "+head+")",true
 })
}
