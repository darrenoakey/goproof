// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original reporting/package.scala15–29 actual exception cause unwrap.
package silicon
type sourceReportingThrowableWitness struct{
 self *sourceReportingThrowableWitness
 isExecutionException func(any)(bool,bool)
 getCause func(any)(any,bool)
}
func(w *sourceReportingThrowableWitness)known()bool{return w!=nil&&w.self==w&&w.isExecutionException!=nil&&w.getCause!=nil}
func sourceReportingUnwrapExecutionExceptions(exception any,w *sourceReportingThrowableWitness)(any,bool){
 if exception==nil||!w.known(){return nil,false}
 // Original do/while: actual getCause before first ExecutionException
 // classification and repeat only for actual nested wrapper.
 cause:=exception
 for{
  next,k:=w.getCause(cause);if !k{return nil,false};cause=next
  isWrapper,k:=w.isExecutionException(cause);if !k{return nil,false}
  if !isWrapper{return cause,true}
 }
}
func sourceReportingExceptionCause(exception any,w *sourceReportingThrowableWitness)(any,bool){
 if exception==nil||!w.known(){return nil,false}
 // Original first match independently before selected unwrap.
 isWrapper,k:=w.isExecutionException(exception);if !k{return nil,false}
 if isWrapper{return sourceReportingUnwrapExecutionExceptions(exception,w)}
 return exception,true
}
