// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original TerminationPlugin.scala288–309.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationMapVerificationResult(x *TerminationPlugin,input VerificationResult)(VerificationResult,bool){
 if _,k:=sourceDefaultPluginFields(x);!k{return nil,false}
 if x.deactivated(){return input,true}
 switch v:=input.(type){
 case *SuccessT:
    if v!=Success{return nil,false};return input,true
 case *Failure:
    errors,k:=ScopedSourceVerificationFailureErrors(v);if !k{return nil,false}
    mapped,k:=sourcewriterlist.MapQualified(errors,func(e AbstractError)(AbstractError,bool){
      switch a:=e.(type){
      case *AssertFailed:
         if !sourceAssertFailedKnown(a){return nil,false}
         // Original AssertFailed(Assert(_),_,_) nested case extraction;
         // actual offending Assert primary exp getter before transform.
         if n,k:=a.OffendingNode().(*Assert);k{_=n.Exp();return sourceTransformedAssertFailed(a)}
      case *PreconditionInAppFalse:if !sourcePreconditionErrorKnown(a){return nil,false}
      case *PredicateInstanceNoAccess:if !sourcePredicateInstanceNoAccessKnown(a){return nil,false}
      case *ConsistencyError:if !sourceConsistencyErrorKnown(a){return nil,false}
      case *TimeoutOccurred:if !sourceTimeoutErrorKnown(a){return nil,false}
      case *AbortedExceptionally:if !sourceAbortedErrorKnown(a){return nil,false}
      case *RefuteFailed:if !sourceRefuteFailedKnown(a){return nil,false}
      case *Internal:if !sourceSiliconInternalKnown(a){return nil,false}
      case AbstractTerminationError:if _,k:=sourceTerminationVerificationErrorFields(a);!k{return nil,false}
      default:return nil,false
      }
      return e,true
    });if !k{return nil,false}
    return sourceNewVerificationFailure(mapped)
 }
 return nil,false
}
