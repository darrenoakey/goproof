// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original DefaultFrontend.scala actual four selected phase transitions.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceFrontendSuccOwner struct{self *Succ;payload any}
func newSourceFrontendSucc(value any)*Succ{
 s:=NewSucc(value);s.sourceSucc=&sourceFrontendSuccOwner{s,value}
 if _,k:=sourceFrontendSuccFields(s);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend Succ"})};return s
}
func sourceFrontendSuccFields(s *Succ)(any,bool){
 if s==nil||s.sourceSucc==nil||s.sourceSucc.self!=s{return nil,false}
 // Closed original selected successful result classes.
 switch v:=s.sourceSucc.payload.(type){
 case *PProgram:if s.a!=v{return nil,false};_,k:=sourcePProgramFields(v);return v,k
 case *Program:if s.a!=v{return nil,false};_,k:=ScopedSourceProgramFieldsOf(v);return v,k
 }
 return nil,false
}
func(b *DefaultFrontendBase)sourcePhaseOwner()*sourceDefaultFrontendState{
 o,k:=b.sourceStateFields();if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend phase fields"})};return o
}
func(b *DefaultFrontendBase)sourcePhaseFailure(o *sourceDefaultFrontendState,r *Fail){
 errors,k:=sourceFrontendFailFields(r);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend phase Fail"})}
 o.errors=sourcewriterlist.Concat(o.errors,errors);b.errors_=o.errors.Values()
}
func(b *DefaultFrontendBase)sourcePhaseParsingSuccess(r *Succ)sourceoption.Option[any]{
 a,k:=sourceFrontendSuccFields(r);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend parsed result"})}
 if _,ok:=a.(*PProgram);!ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend parsed class"})}
 return sourceoption.Some[any](a)
}
func(b *DefaultFrontendBase)sourcePhaseProgramSuccess(r *Succ)sourceoption.Option[*Program]{
 a,k:=sourceFrontendSuccFields(r);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend translated result"})}
 p,ok:=a.(*Program);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend translated class"})}
 return sourceoption.Some(p)
}
func(b *DefaultFrontendBase)sourceParsing2(){
 o:=b.sourcePhaseOwner();self:=b.Self().(DefaultFrontend)
 if frontendStateLt(self.State(),DefaultStates.InputSet()){panic(rt.NewRuntimeException("The translator has not been initialized, or there is no input set."))}
 if rt.Equal(self.State(),DefaultStates.InputSet()){
    switch r:=self.DoParsing(o.input.Get()).(type){
    case *Succ:o.parsing=b.sourcePhaseParsingSuccess(r);b.parsingResult_=sourceFrontendNativeOption(o.parsing)
    case *Fail:b.sourcePhaseFailure(o,r)
    default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend parsing result"})
    }
    b.state_=DefaultStates.Parsing()
 }
}
func(b *DefaultFrontendBase)sourceSemanticAnalysis2(){
 o:=b.sourcePhaseOwner();self:=b.Self().(DefaultFrontend)
 if rt.Equal(self.State(),DefaultStates.Parsing())&&o.errors.IsEmpty(){
    switch r:=self.DoSemanticAnalysis(o.parsing.Get()).(type){
    case *Succ:o.semantic=b.sourcePhaseParsingSuccess(r);b.semanticAnalysisResult_=sourceFrontendNativeOption(o.semantic)
    case *Fail:b.sourcePhaseFailure(o,r)
    default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend semantic result"})
    }
    b.state_=DefaultStates.SemanticAnalysis()
 }
}
func(b *DefaultFrontendBase)sourceTranslation2(){
 o:=b.sourcePhaseOwner();self:=b.Self().(DefaultFrontend)
 if rt.Equal(self.State(),DefaultStates.SemanticAnalysis())&&o.errors.IsEmpty(){
    switch r:=self.DoTranslation(o.semantic.Get()).(type){
    case *Succ:o.program=b.sourcePhaseProgramSuccess(r);b.program_=sourceFrontendNativeOption(o.program)
    case *Fail:b.sourcePhaseFailure(o,r)
    default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend translation result"})
    }
    b.state_=DefaultStates.Translation()
 }
}
func(b *DefaultFrontendBase)sourceConsistencyCheck2(){
 o:=b.sourcePhaseOwner();self:=b.Self().(DefaultFrontend)
 if rt.Equal(self.State(),DefaultStates.Translation())&&o.errors.IsEmpty(){
    switch r:=self.DoConsistencyCheck(o.program.Get()).(type){
    case *Succ:o.program=b.sourcePhaseProgramSuccess(r);b.program_=sourceFrontendNativeOption(o.program)
    case *Fail:b.sourcePhaseFailure(o,r)
    default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend consistency result"})
    }
    b.state_=DefaultStates.ConsistencyCheck()
 }
}
