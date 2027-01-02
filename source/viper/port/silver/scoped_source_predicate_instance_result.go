// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original PredicateInstancePlugin.scala96–118.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourcePIMapVerificationResult(x *PredicateInstancePlugin,input VerificationResult)(VerificationResult,bool){
 if _,k:=sourceDefaultPluginFields(x);!k{return nil,false}
 switch v:=input.(type){
 case *SuccessT:
   if v!=Success{return nil,false};return input,true
 case *Failure:
   errors,k:=ScopedSourceVerificationFailureErrors(v);if !k{return nil,false}
   mapped,k:=sourcewriterlist.MapQualified(errors,func(e AbstractError)(AbstractError,bool){
      switch a:=e.(type){
      case *PreconditionInAppFalse:
         if !sourcePreconditionErrorKnown(a){return nil,false}
         return sourceTransformedSelectedError(a)
      case *Internal,*AssertFailed,*PredicateInstanceNoAccess,AbstractTerminationError:
         if !sourcePIKnownAbstractError(e.(AbstractVerificationError)){return nil,false}
      case *ConsistencyError:if !sourceConsistencyErrorKnown(a){return nil,false}
      case *TimeoutOccurred:if !sourceTimeoutErrorKnown(a){return nil,false}
      case *AbortedExceptionally:if !sourceAbortedErrorKnown(a){return nil,false}
      case *RefuteFailed:if !sourceRefuteFailedKnown(a){return nil,false}
      default:return nil,false
      }
      return e,true
   });if !k{return nil,false}
   return sourceNewVerificationFailure(mapped)
 }
 return nil,false
}
