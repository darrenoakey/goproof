// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon.scala215–230 selected generic caught Exception Right.
package silicon
import "gobra-direct/viper/silver"
func sourceSiliconCatchOtherException(x *Silicon,exception any,w *sourceSiliconExecutorEffects)(*silver.Failure,bool){
 // Original second catch pattern Exception then independent
 // disableCatchingExceptions guard (true rethrow path held).
 isException,k:=w.exceptionClass.isException(exception);if !k||!isException{return nil,false}
 disabled,k:=w.disableCatchingExceptions(x.config_);if !k||disabled{return nil,false}
 if !w.assertVerified(x.config_){return nil,false}
 converted,k:=sourceReportingExceptionToViperError(exception,w.exceptionClass);if !k{return nil,false}
 right,k:=converted.(*sourceReportingExceptionRight);if !k||right==nil||right.value==nil{return nil,false} // original Left rethrow held
 cause,failure:=right.value.cause,right.value.failure
 // Original reporter receiver then fresh ExceptionReport containing
 // original caught exception, not unwrapped cause.
 reporter:=x.reporter;if reporter==nil{return nil,false}
 original,k:=exception.(*sourceJavaThrowable);if !k||!original.known(){return nil,false}
 report,k:=silver.ScopedSourceNewExceptionReport(original,original.toString);if !k||!w.report(reporter,report){return nil,false}
 // Independent original logger receiver, actual debug exception overload.
 logger,k:=w.prefix.run.logger(x);if !k||logger==nil||!w.debugException(logger,"An exception occurred:",cause){return nil,false}
 return failure,true
}
