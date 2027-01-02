// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefutePlugin.scala79–82 selected partitionMap pattern.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceRefutePartitionVerificationError(err AbstractError)(*sourcewriterlist.SourcePartitionEither[*sourceRefutePositionPair,AbstractError],bool){
 switch x:=err.(type){
 case *AssertFailed:
   if !sourceAssertFailedKnown(x){return nil,false}
   // Original AssertFailed first-list extractor then actual
   // NodeWithRefuteInfo(RefuteInfo(r)), independent r.pos.
   info,k:=sourceNodeWithRefuteInfo(x.offendingNode);if !k{return nil,false}
   if info.IsDefined(){
      o,k:=sourceRefuteInfoFields(info.Get());if !k{return nil,false}
      r:=o.refute
      return sourcewriterlist.PartitionLeft[*sourceRefutePositionPair,AbstractError](&sourceRefutePositionPair{r,r.Pos()}),true
   }
 case *PreconditionInAppFalse:if !sourcePreconditionErrorKnown(x){return nil,false}
 case *PredicateInstanceNoAccess:if !sourcePredicateInstanceNoAccessKnown(x){return nil,false}
 case AbstractTerminationError:if _,k:=sourceTerminationVerificationErrorFields(x);!k{return nil,false}
 case *ConsistencyError:if !sourceConsistencyErrorKnown(x){return nil,false}
 case *TimeoutOccurred:if !sourceTimeoutErrorKnown(x){return nil,false}
 case *AbortedExceptionally:if !sourceAbortedErrorKnown(x){return nil,false}
 case *RefuteFailed:if !sourceRefuteFailedKnown(x){return nil,false}
 case *Internal:if !sourceSiliconInternalKnown(x){return nil,false}
 default:return nil,false
 }
 // Actual catch-all preserves original error as Right.
 return sourcewriterlist.PartitionRight[*sourceRefutePositionPair,AbstractError](err),true
}
func sourceRefuteMapVerificationResult(x *RefutePlugin,n Node,input VerificationResult,format sourceRefuteNodeString)(VerificationResult,bool){
 if format==nil{return nil,false}
 return sourceRefuteMapVerificationResultsForNode(x,n,input,sourceRefutePartitionVerificationError,func(r *Refute)(AbstractError,bool){return sourceNewMissingRefuteError(r,format)})
}
