// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SilFrontend.scala308–335.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")
func sourceFrontendFailureCriterion(e AbstractError)(string,bool){
 // Original failureFilterAndGroupingCriterion applies a second
 // actual inherited transformedError only for VerificationError.
 var transformed AbstractError=e
 if v,k:=e.(AbstractVerificationError);k{
    x,k:=sourceTransformedSelectedError(v);if !k{return "",false};transformed=x
 }
 return sourceActualErrorReadable(transformed)
}
func sourceFrontendDistinctErrors(errors sourcewriterlist.List[AbstractError])(sourcewriterlist.List[AbstractError],bool){
 var no sourcewriterlist.List[AbstractError]
 keys,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,true});if !k{return no,false}
 seen,k:=scalachamp.NewSourceDistinctSet(keys);if !k{return no,false}
 // Original StrictOptimizedSeqOps.distinctBy: criterion once,
 // mutable HashSet.add before builder appends original retained error.
 return sourcewriterlist.DistinctQualified(errors,func(e AbstractError)(bool,bool){
    key,k:=sourceFrontendFailureCriterion(e);if !k{return false,false}
    return seen.Add(key)
 })
}
func(b *SilFrontendBase)sourceFinish()bool{
 o,k:=b.sourceStateFields();if !k{return false}
 self:=b.Self().(SilFrontend)
 result:=self.Result()
 transformed,k:=sourceVerificationTransformedResult(result);if !k{return false}
 res,k:=sourcePluginBeforeFinish(self.Plugins(),transformed);if !k{return false}
 var filtered VerificationResult
 switch r:=res.(type){
 case *SuccessT:if r!=Success{return false};filtered=res
 case *Failure:
    errors,k:=ScopedSourceVerificationFailureErrors(r);if !k{return false}
    distinct,k:=sourceFrontendDistinctErrors(errors);if !k{return false}
    f,k:=sourceNewVerificationFailure(distinct);if !k{return false};filtered=f
 default:return false
 }
 o.verification=sourceoption.Some(filtered);b.verificationResult_=sourceFrontendNativeOption(o.verification)
 switch f:=filtered.(type){
 case *SuccessT:
    reporter:=self.Reporter();name:=self.Verifier().Name();elapsed:=self.GetTime()
    reporter.Report(NewOverallSuccessMessage(name,Time(elapsed)))
 case *Failure:
    reporter:=self.Reporter();name:=self.Verifier().Name();elapsed:=self.GetTime()
    reporter.Report(NewOverallFailureMessage(name,Time(elapsed),f))
 default:return false
 }
 return true
}
