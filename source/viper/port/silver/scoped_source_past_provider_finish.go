// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original SilFrontend.finish and SilverPluginManager.beforeFinish,
// selected Success and original default plugin receiver family only.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourcePAstBeforeFinish(manager *SilverPluginManager,input VerificationResult)(VerificationResult,bool){
 if input!=Success{return nil,false}
 if _,known:=sourceEmptyPluginManagerFields(manager);known{return input,true}
 owner,known:=sourceArrayPluginManagerFields(manager);if !known{return nil,false}
 acc:=input
 if !owner.plugins.Each(func(plugin SilverPlugin)bool{
  if _,known:=sourceDefaultPluginFields(plugin);!known{return false}
  // All selected original four default plugin classes inherit
  // SilverPlugin.beforeFinish(input)=input. Actual ordered callback.
  acc=plugin.BeforeFinish(acc)
  return acc==Success
 }){return nil,false}
 return acc,true
}
func(x *ViperPAstProvider)sourceFinishSuccess()bool{
 o,known:=x.sourceStateFields();if !known{return false}
 self:=x.Self().(SilFrontend)
 // Original result.transformedResult; selected Success singleton
 // actual method retains source object. Failure path held.
 result:=self.Result()
 if result!=Success{return false}
 transformed:=result.TransformedResult()
 filtered,known:=sourcePAstBeforeFinish(self.Plugins(),transformed);if !known||filtered!=Success{return false}
 // Original Success match retains exact res and assigns fresh Some
 // before independent reporter/verifier/name/time demand.
 o.verification=sourceoption.Some(filtered);x.verificationResult_=sourceFrontendNativeOption(o.verification)
 reporter:=self.Reporter()
 name:=self.Verifier().Name()
 elapsed:=self.GetTime()
 reporter.Report(NewOverallSuccessMessage(name,Time(elapsed)))
 return true
}
func(x *ViperPAstProvider)Finish(){
 if x.sourceState!=nil{
  if !x.sourceFinishSuccess(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source ViperPAstProvider finish"})}
  return
 }
 x.SilFrontendBase.Finish()
}
