// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original reporting/package.scala43–63 selected runVerifier List.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/silver")
func sourceSiliconConvertToViperResult(r VerificationResult)(silver.VerificationResult,bool){
 if _,k:=sourceSiliconResultFields(r);!k{return nil,false}
 switch v:=r.(type){
 case *Success,*Unreachable:return silver.Success,true
 case *Failure:
    // Original Failure(message, _) then VprFailure(Seq(message)).
    message:=v.Message();return silver.ScopedSourceSiliconFailureErrors(sourcewriterlist.Literal[silver.AbstractError](message))
 };return nil,false
}
func sourceSiliconConvertToViperResults(results sourcewriterlist.List[VerificationResult])(sourcewriterlist.List[silver.VerificationResult],bool){return sourcewriterlist.MapQualified(results,sourceSiliconConvertToViperResult)}
func sourceSiliconCondenseToViperResult(results sourcewriterlist.List[VerificationResult])(silver.VerificationResult,bool){
 mapped,k:=sourceSiliconConvertToViperResults(results);if !k{return nil,false}
 // Original complete map before independent strict List.collect,
 // then independent actual flatten, retained occurrence order.
 collected,k:=sourcewriterlist.CollectQualified(mapped,func(r silver.VerificationResult)(sourcewriterlist.List[silver.AbstractError],bool,bool){
    if f,k:=r.(*silver.Failure);k{errors,k:=silver.ScopedSourceVerificationFailureErrors(f);return errors,true,k}
    return sourcewriterlist.List[silver.AbstractError]{},false,r==silver.Success
 });if !k{return nil,false}
 errors,k:=sourcewriterlist.FlatMapSeq(collected,func(e sourcewriterlist.List[silver.AbstractError])(sourcewriterlist.List[silver.AbstractError],sourcewritervec.SourceWriterEffectVector[silver.AbstractError],bool){return e,sourcewritervec.SourceWriterEffectVector[silver.AbstractError]{},e.Known()});if !k{return nil,false}
 if errors.IsEmpty(){return silver.Success,true};return silver.ScopedSourceSiliconFailureErrors(errors)
}
