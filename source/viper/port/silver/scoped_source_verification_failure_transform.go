// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original VerificationResult.scala20–37 and AbstractError.transformedError.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceVerificationFailureTransformed(f *Failure)(*Failure,bool){
 errors,k:=ScopedSourceVerificationFailureErrors(f);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(errors,func(err AbstractError)(AbstractError,bool){
   switch x:=err.(type){
   case AbstractVerificationError:
      if !sourcePIKnownAbstractError(x){return nil,false}
      return sourceTransformedSelectedError(x)
   case *ParseError,*ParseWarning,*TypecheckerError,*TypecheckerWarning:
      if _,k:=sourceDiagnosticReportFields(err);!k{return nil,false}
      return err.TransformedError(),true
   case *TimeoutOccurred:if !sourceTimeoutErrorKnown(x){return nil,false};return x.TransformedError(),true
   case *AbortedExceptionally:if !sourceAbortedErrorKnown(x){return nil,false};return x.TransformedError(),true
   case *ConsistencyError:
      if !sourceConsistencyErrorKnown(x){return nil,false}
      // Original AbstractError.transformedError returns this.
      return x.TransformedError(),true
   }
   return nil,false
 })
 if !k{return nil,false}
 return sourceNewVerificationFailure(mapped)
}
func sourceVerificationTransformedResult(result VerificationResult)(VerificationResult,bool){
 switch r:=result.(type){
 case *SuccessT:if r!=Success{return nil,false};return r.TransformedResult(),true
 case *Failure:return sourceVerificationFailureTransformed(r)
 }
 return nil,false
}
