// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefutePlugin.scala76–98 selected result mapping source caller.
// Concrete backend error and RefutationTrue pretty-printer witnesses remain held.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceRefuteResultPartition struct{
 occurrences sourcewriterlist.List[*sourceRefutePositionPair]
 others sourcewriterlist.List[AbstractError]
}
type sourceRefutePartitionError func(AbstractError)(*sourcewriterlist.SourcePartitionEither[*sourceRefutePositionPair,AbstractError],bool)
type sourceRefuteMissingError func(*Refute)(AbstractError,bool)
func sourceRefuteMapVerificationResultsForNode(x *RefutePlugin,n Node,input VerificationResult,partitionError sourceRefutePartitionError,missingError sourceRefuteMissingError)(VerificationResult,bool){
 if _,known:=sourceDefaultPluginFields(x);!known{return nil,false}
 if partitionError==nil||missingError==nil{return nil,false}
 var reported sourcewriterlist.List[*sourceRefutePositionPair]
 var others sourcewriterlist.List[AbstractError]
 switch v:=input.(type){
 case *SuccessT:
  if v!=Success{return nil,false}
  // Original Success case allocates fresh Tuple2(Seq.empty,Seq.empty).
  pair:=&sourceRefuteResultPartition{sourcewriterlist.Nil[*sourceRefutePositionPair](),sourcewriterlist.Nil[AbstractError]()}
  reported,others=pair.occurrences,pair.others
 case *Failure:
  errors,known:=ScopedSourceVerificationFailureErrors(v);if !known{return nil,false}
  pair,known:=sourcewriterlist.PartitionMapQualified(errors,partitionError);if !known{return nil,false}
  reported,others=pair.Left(),pair.Right()
 default:return nil,false
 }
 contained,known:=sourceRefutesContainedInNode(n);if !known{return nil,false}
 missing,known:=sourceRefuteMissingOccurrences(contained,reported);if !known{return nil,false}
 errors,known:=sourcewriterlist.MapQualified(missing,func(pair *sourceRefutePositionPair)(AbstractError,bool){
   if pair==nil{return nil,false}
   return missingError(pair.refute)
 });if !known{return nil,false}
 all:=sourcewriterlist.Concat(others,errors)
 if all.IsEmpty(){return Success,true}
 return sourceNewVerificationFailure(all)
}
