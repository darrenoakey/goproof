// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original DefaultMainVerifier.scala675–676.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceSiliconExtractAllVerificationResults(res VerificationResult)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult];owner,k:=sourceSiliconResultFields(res);if !k{return no,false}
 previous:=owner.previous
 var result sourcewriterlist.List[VerificationResult]
 if previous.Len()==0{result=sourcewriterlist.Nil[VerificationResult]()}else{
  it,k:=sourcewritervec.NewSourceFittingVectorIterator(previous);if !k{return no,false}
  // List.from non-List receiver uses prependedAll; initial iterator
  // hasNext immediately followed by first next, then one hasNext
  // before each subsequent next.
  result,k=sourcewriterlist.FromIteratorQualified(func()(VerificationResult,bool,bool){
   more,k:=it.HasNext();if !k||!more{return nil,false,k};v,k:=it.Next();return v,k,k
  });if !k{return no,false}
 }
 // Original result :: previous.toList, fresh head after full List.
 return sourcewriterlist.Cons(res,result),true
}
