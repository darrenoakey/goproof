// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala206–234 nested lazy PAstProvider,
// exact code.hashCode Short string and retained original _input.
package silver
import("strconv";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceTerminationPAstBinding struct{
 self *sourceTerminationPAstBinding
 reflection *sourcePluginReflection
 execution *ScopedSourceFrontendExecution
 silentLogger func()(*logging.Logger,bool)
}
func sourceNewTerminationPAstBinding(reflection *sourcePluginReflection,execution *ScopedSourceFrontendExecution,silentLogger func()(*logging.Logger,bool))(*sourceTerminationPAstBinding,bool){
 if !sourcePluginReflectionKnown(reflection)||!sourceFrontendExecutionKnown(execution)||silentLogger==nil{return nil,false}
 x:=&sourceTerminationPAstBinding{reflection:reflection,execution:execution,silentLogger:silentLogger};x.self=x;return x,true
}
func sourceTerminationPAstBindingKnown(x *sourceTerminationPAstBinding)bool{
 return x!=nil&&x.self==x&&sourcePluginReflectionKnown(x.reflection)&&sourceFrontendExecutionKnown(x.execution)&&x.silentLogger!=nil
}
func(x *TerminationPlugin)sourcePAstProvider()(*PAstProviderT,bool){
 o,known:=sourceDefaultPluginFields(x);if !known||o.pastReflection==nil||o.pastReflection.pastProvider==nil{return nil,false}
 // Original nested object demand at actual generate call, same lazy.
 return x.pAstProvider.GetQualified(func()(*PAstProviderT,bool){
  binding,known:=o.pastReflection.pastProvider(o.pastReflection)
  if !known||!sourceTerminationPAstBindingKnown(binding)||binding.reflection!=o.pastReflection{return nil,false}
  reporter:=NoopReporter
  logger,known:=binding.silentLogger();if !known||logger==nil{return nil,false}
  next:=&PAstProviderT{sourceBinding:binding}
  next.ViperPAstProvider.initViperPAstProviderMode(next,reporter,logger,false,true,binding.reflection)
  return next,true
 },func(v *PAstProviderT)bool{return v!=nil&&v.Self()==v&&sourceTerminationPAstBindingKnown(v.sourceBinding)&&v.sourceBinding.reflection==o.pastReflection&&v.fp_!=nil&&v.fp_.sourceParserMode})
}
func(x *PAstProviderT)sourceSetCode(code string)bool{
 if x==nil||!sourceTerminationPAstBindingKnown(x.sourceBinding){return false}
 owner,known:=x.sourceStateFields();if !known{return false}
 owner.input=sourceoption.Some(code);x.input_=sourceFrontendNativeOption(owner.input)
 return true
}
func(x *PAstProviderT)sourceResetRetainedInput(input *rt.Path)bool{
 if x==nil||!sourceTerminationPAstBindingKnown(x.sourceBinding){return false}
 owner,known:=x.sourceStateFields();if !known{return false}
 if frontendStateLt(x.State(),DefaultStates.Initialized()){panic(rt.NewRuntimeException("The translator has not been initialized."))}
 x.state_=DefaultStates.InputSet()
 owner.file=sourceoption.Some(input);x.inputFile_=sourceFrontendNativeOption(owner.file)
 // Original _input deliberately retained, no fresh source Some here.
 owner.errors=sourcewriterlist.Nil[AbstractError]();x.errors_=owner.errors.Values()
 owner.parsing=sourceoption.None[any]();x.parsingResult_=sourceFrontendNativeOption(owner.parsing)
 owner.semantic=sourceoption.None[any]();x.semanticAnalysisResult_=sourceFrontendNativeOption(owner.semantic)
 owner.verification=sourceoption.None[VerificationResult]();x.verificationResult_=sourceFrontendNativeOption(owner.verification)
 owner.program=sourceoption.None[*Program]();x.program_=sourceFrontendNativeOption(owner.program)
 x.ResetMessages()
 return true
}
func(x *PAstProviderT)sourceGenerateViperPAst(code string)(sourceoption.Option[*PProgram],bool){
 var no sourceoption.Option[*PProgram]
 if x==nil||!sourceTerminationPAstBindingKnown(x.sourceBinding){return no,false}
 // Original String.hashCode then Short narrowing then decimal string.
 hash,known:=scalavalue.ScalaUTF16StringHash(code);if !known{return no,false}
 codeID:=strconv.FormatInt(int64(int16(hash)),10)
 if !x.sourceSetCode(code){return no,false}
 args:=sourcewriterlist.Literal("--ignoreFile",codeID)
 x.ExecuteScopedSource(args,sourceoption.None[FileLoader](),x.sourceBinding.execution)
 owner,known:=x.sourceStateFields();if !known{return no,false}
 if !owner.errors.IsEmpty(){return sourceoption.None[*PProgram](),true}
 if owner.semantic.IsEmpty(){return no,false}
 p,ok:=owner.semantic.Get().(*PProgram);if !ok{return no,false}
 if _,known:=sourcePProgramFields(p);!known{return no,false}
 return sourceoption.Some(p),true
}
