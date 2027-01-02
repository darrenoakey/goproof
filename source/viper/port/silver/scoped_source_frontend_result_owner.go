// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// ViperAstProvider.scala original result, retained Failure.errors
// and selected exported actual source Frontend getters.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceVerificationFailureOwner struct{self *Failure;errors sourcewriterlist.List[AbstractError]}
func ScopedSourceVerificationFailureErrors(f *Failure)(sourcewriterlist.List[AbstractError],bool){
 var no sourcewriterlist.List[AbstractError]
 if f==nil||f.sourceFailure==nil||f.sourceFailure.self!=f{return no,false}
 v:=f.sourceFailure.errors
 return v,sourceProgramListMatches(v,f.errors)
}
func sourceNewVerificationFailure(errors sourcewriterlist.List[AbstractError])(*Failure,bool){
 if !errors.Known(){return nil,false}
 f:=NewFailure(errors.Values());f.sourceFailure=&sourceVerificationFailureOwner{f,errors}
 _,k:=ScopedSourceVerificationFailureErrors(f);return f,k
}
func(x *ViperAstProvider)sourceAstProviderResult()VerificationResult{
 o,k:=x.sourceStateFields();if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ViperAstProvider result"})}
 if o.errors.IsEmpty()&&o.program.IsDefined(){
    if x.State().Id()<DefaultStates.ConsistencyCheck().Id(){panic(rt.NewIllegalArgumentException("requirement failed"))}
    return Success
 }
 failure,k:=sourceNewVerificationFailure(o.errors);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ViperAstProvider Failure"})}
 return failure
}
func(b *DefaultFrontendBase)ScopedSourceFrontendErrors()(sourcewriterlist.List[AbstractError],bool){
 o,k:=b.sourceStateFields();if !k{return sourcewriterlist.List[AbstractError]{},false}
 return o.errors,true
}
func(b *DefaultFrontendBase)ScopedSourceFrontendTranslationResult()(*Program,bool){
 o,k:=b.sourceStateFields();if !k{return nil,false}
 if o.program.IsEmpty(){return nil,false} // original error logger/throw path held
 p:=o.program.Get();_,k=ScopedSourceProgramFieldsOf(p);return p,k
}
