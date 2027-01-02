// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original reporting/package.scala24–38 selected Exception/Error arms.
package silicon
import "gobra-direct/viper/silver"
// Actual selected fresh Right tuple and separate Either case owners.
type sourceReportingExceptionPair struct{cause *sourceJavaThrowable;failure *silver.Failure}
type sourceReportingExceptionEither interface{sourceReportingExceptionEither()}
type sourceReportingExceptionLeft struct{errorValue *sourceJavaThrowable}
type sourceReportingExceptionRight struct{value *sourceReportingExceptionPair}
func(*sourceReportingExceptionLeft)sourceReportingExceptionEither(){}
func(*sourceReportingExceptionRight)sourceReportingExceptionEither(){}
type sourceReportingExceptionClassWitness struct{
 self *sourceReportingExceptionClassWitness
 throwable *sourceReportingThrowableWitness
 aborted *sourceReportingAbortedEffects
 isSiliconException func(any)(bool,bool)
 isException func(any)(bool,bool)
 isError func(any)(bool,bool)
}
func(w *sourceReportingExceptionClassWitness)known()bool{return w!=nil&&w.self==w&&w.throwable.known()&&w.aborted!=nil&&w.isSiliconException!=nil&&w.isException!=nil&&w.isError!=nil}
func sourceReportingExceptionToViperError(exception any,w *sourceReportingExceptionClassWitness)(sourceReportingExceptionEither,bool){
 if exception==nil||!w.known(){return nil,false}
 cause,k:=sourceReportingExceptionCause(exception,w.throwable);if !k{return nil,false}
 // Original stable pattern order SiliconException before Exception
 // then java.lang.Error. Actual class witnesses independent; source
 // SiliconException.asViperError branch held until actual owner port.
 silicon,k:=w.isSiliconException(cause);if !k||silicon{return nil,false}
 isException,k:=w.isException(cause);if !k{return nil,false}
 if isException{
  e,k:=cause.(*sourceJavaThrowable);if !k||!e.known(){return nil,false}
  failure,k:=sourceReportingAbortedFailure(e,w.aborted);if !k{return nil,false}
  pair:=&sourceReportingExceptionPair{e,failure}
  return &sourceReportingExceptionRight{pair},true
 }
 isError,k:=w.isError(cause);if !k||!isError{return nil,false}
 e,k:=cause.(*sourceJavaThrowable);if !k||!e.known(){return nil,false}
 return &sourceReportingExceptionLeft{e},true
}
