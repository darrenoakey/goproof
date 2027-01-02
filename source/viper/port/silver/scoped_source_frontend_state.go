// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Frontend.scala actual DefaultFrontend field initializers and
// StringViperAstProvider.reset direct inherited mutable state.
package silver
import(
 "reflect"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourceDefaultFrontendState struct{
 base *DefaultFrontendBase
 self DefaultFrontend
 verifier sourceoption.Option[Verifier]
 verifyWitness *sourceFrontendVerifyWitness
 chopperEffects *sourceChopperMetricEffects
 input sourceoption.Option[string]
 file sourceoption.Option[*rt.Path]
 errors sourcewriterlist.List[AbstractError]
 parsing,semantic sourceoption.Option[any]
 verification sourceoption.Option[VerificationResult]
 program sourceoption.Option[*Program]
}
func sourceFrontendNativeOption[A any](v sourceoption.Option[A])rt.Option[A]{
 if !v.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend Option"})}
 if v.IsEmpty(){return rt.None[A]()};return rt.Some(v.Get())
}
func sourceFrontendOptionMatches[A any](v sourceoption.Option[A],native rt.Option[A])bool{
 if !v.Known()||v.IsDefined()!=native.IsDefined(){return false}
 if v.IsEmpty(){return true}
 a,b:=any(v.Get()),any(native.Get())
 if a==nil||b==nil{return a==nil&&b==nil}
 ta,tb:=reflect.TypeOf(a),reflect.TypeOf(b)
 return ta==tb&&ta.Comparable()&&a==b
}
func(b *DefaultFrontendBase)sourceStateFields()(*sourceDefaultFrontendState,bool){
 o:=b.sourceState
 if o==nil||o.base!=b||b.Self()!=o.self||
 !sourceFrontendOptionMatches(o.verifier,b.verifier_)||
 !sourceFrontendOptionMatches(o.input,b.input_)||!sourceFrontendOptionMatches(o.file,b.inputFile_)||
 !sourceProgramListMatches(o.errors,b.errors_)||
 !sourceFrontendOptionMatches(o.parsing,b.parsingResult_)||!sourceFrontendOptionMatches(o.semantic,b.semanticAnalysisResult_)||
 !sourceFrontendOptionMatches(o.verification,b.verificationResult_)||!sourceFrontendOptionMatches(o.program,b.program_){return nil,false}
 return o,true
}
func(b *DefaultFrontendBase)sourceInitDefaultState(self DefaultFrontend,loader FileLoader){
 o:=&sourceDefaultFrontendState{base:b,self:self}
 b.state_=DefaultStates.Initial()
 o.verifier=sourceoption.None[Verifier]();b.verifier_=sourceFrontendNativeOption(o.verifier)
 if loader==nil{loader=DiskLoaderObj};b.loader_=loader
 o.input=sourceoption.None[string]();b.input_=sourceFrontendNativeOption(o.input)
 o.file=sourceoption.None[*rt.Path]();b.inputFile_=sourceFrontendNativeOption(o.file)
 o.errors=sourcewriterlist.Nil[AbstractError]();b.errors_=o.errors.Values()
 o.parsing=sourceoption.None[any]();b.parsingResult_=sourceFrontendNativeOption(o.parsing)
 o.semantic=sourceoption.None[any]();b.semanticAnalysisResult_=sourceFrontendNativeOption(o.semantic)
 o.verification=sourceoption.None[VerificationResult]();b.verificationResult_=sourceFrontendNativeOption(o.verification)
 o.program=sourceoption.None[*Program]();b.program_=sourceFrontendNativeOption(o.program)
 b.sourceState=o
 if _,known:=b.sourceStateFields();!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DefaultFrontend fields"})}
}
func(b *DefaultFrontendBase)sourceInitVerifier(verifier Verifier){
 o,known:=b.sourceStateFields();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DefaultFrontend init"})}
 b.state_=DefaultStates.Initialized()
 o.verifier=sourceoption.Some(verifier);b.verifier_=sourceFrontendNativeOption(o.verifier)
}
func(b *DefaultFrontendBase)sourceResetText(input *rt.Path,program string){
 o,known:=b.sourceStateFields();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source StringViperAstProvider reset"})}
 self:=b.Self().(DefaultFrontend)
 if frontendStateLt(self.State(),DefaultStates.Initialized()){panic(rt.NewRuntimeException("The translator has not been initialized."))}
 b.state_=DefaultStates.InputSet()
 o.file=sourceoption.Some(input);b.inputFile_=sourceFrontendNativeOption(o.file)
 o.input=sourceoption.Some(program);b.input_=sourceFrontendNativeOption(o.input)
 o.errors=sourcewriterlist.Nil[AbstractError]();b.errors_=o.errors.Values()
 o.parsing=sourceoption.None[any]();b.parsingResult_=sourceFrontendNativeOption(o.parsing)
 o.semantic=sourceoption.None[any]();b.semanticAnalysisResult_=sourceFrontendNativeOption(o.semantic)
 o.verification=sourceoption.None[VerificationResult]();b.verificationResult_=sourceFrontendNativeOption(o.verification)
 o.program=sourceoption.None[*Program]();b.program_=sourceFrontendNativeOption(o.program)
 self.ResetMessages()
}
