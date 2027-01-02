// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Frontend.scala264–281 and SilFrontend.scala263–301.
// Actual backend source call must be bound to the retained verifier.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
type sourceFrontendVerifyWitness struct{
 verifier Verifier
 invoke func(Verifier,*Program)(VerificationResult,bool)
}
func sourceBindFrontendVerify(b *DefaultFrontendBase,w *sourceFrontendVerifyWitness)bool{
 o,k:=b.sourceStateFields();if !k||w==nil||w.invoke==nil||!o.verifier.IsDefined()||o.verifier.Get()!=w.verifier||o.verifyWitness!=nil{return false}
 o.verifyWitness=w;return true
}
func sourceFrontendVerificationResultKnown(result VerificationResult)bool{
 switch r:=result.(type){
 case *SuccessT:return r==Success
 case *Failure:_,k:=ScopedSourceVerificationFailureErrors(r);return k
 }
 return false
}
func(b *DefaultFrontendBase)sourceVerification2()bool{
 o,k:=b.sourceStateFields();if !k{return false}
 self:=b.Self().(DefaultFrontend)
 if rt.Equal(self.State(),DefaultStates.ConsistencyCheck())&&o.errors.IsEmpty(){
    verifier:=o.verifier.Get()
    program:=o.program.Get()
    if o.verifyWitness==nil||o.verifyWitness.verifier!=verifier||o.verifyWitness.invoke==nil{return false}
    result,k:=o.verifyWitness.invoke(verifier,program);if !k||!sourceFrontendVerificationResultKnown(result){return false}
    o.verification=sourceoption.Some(result);b.verificationResult_=sourceFrontendNativeOption(o.verification)
    if !o.verification.IsDefined(){return false}
    b.state_=DefaultStates.Verification()
 }
 return true
}
func(b *SilFrontendBase)sourceVerificationFilter(input *Program)(DefaultFrontend_Result,bool){
 self:=b.Self().(SilFrontend)
 before,k:=sourcePluginManagerBeforeMethodFilter(self.Plugins(),input);if !k{return nil,false}
 if before.IsEmpty(){
    errors,k:=sourcePluginManagerErrors(self.Plugins());if !k{return nil,false};return sourceFrontendFailure(errors),true
 }
 inputPlugin:=before.Get()
 config,k:=sourceFrontendConfigValue(b);if !k||config==nil{return nil,false}
 selected,k:=config.selectOption.ToOption();if !k{return nil,false}
 program:=inputPlugin
 if selected.IsDefined(){program,k=b.sourceFrontendChopperSelect(inputPlugin,selected.Get());if !k{return nil,false}}
 prepared,k:=sourcePluginManagerBeforeVerify(self.Plugins(),program,sourcePrettyRenderDecreases);if !k{return nil,false}
 if prepared.IsDefined(){return newSourceFrontendSucc(prepared.Get()),true}
 errors,k:=sourcePluginManagerErrors(self.Plugins());if !k{return nil,false};return sourceFrontendFailure(errors),true
}
func(b *SilFrontendBase)sourceSilVerification2()bool{
 o,k:=b.sourceStateFields();if !k{return false}
 self:=b.Self().(SilFrontend)
 if rt.Equal(self.State(),DefaultStates.ConsistencyCheck())&&o.errors.IsEmpty(){
    r,k:=b.sourceVerificationFilter(o.program.Get());if !k{return false}
    switch v:=r.(type){
    case *Succ:o.program=b.sourcePhaseProgramSuccess(v);b.program_=sourceFrontendNativeOption(o.program)
    case *Fail:b.sourcePhaseFailure(o,v)
    default:return false
    }
 }
 if !b.DefaultFrontendBase.sourceVerification2(){return false}
 // Original Option.map: None no callback; Some callback receiver
 // Plugins then retained program.get before actual result.
 if o.verification.IsDefined(){
    result,k:=sourcePluginMapProgram(self.Plugins(),o.program.Get(),o.verification.Get());if !k{return false}
    o.verification=sourceoption.Some(result)
 }else{o.verification=sourceoption.None[VerificationResult]()}
 b.verificationResult_=sourceFrontendNativeOption(o.verification)
 return true
}
func(b *DefaultFrontendBase)sourceDefaultResult()VerificationResult{
 o:=b.sourcePhaseOwner()
 self:=b.Self().(DefaultFrontend)
 if o.errors.IsEmpty(){
    if self.State().Id()<DefaultStates.Verification().Id(){panic(rt.NewIllegalArgumentException("requirement failed"))}
    result:=o.verification.Get();if !sourceFrontendVerificationResultKnown(result){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend result"})}
    return result
 }
 result,k:=sourceNewVerificationFailure(o.errors);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend Failure"})};return result
}
