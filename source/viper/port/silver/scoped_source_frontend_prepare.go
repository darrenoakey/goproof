// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ViperAstProvider.configureVerifier and SilFrontend.scala
//163–192 prepare source config/command-line and status branches.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func(x *ViperAstProvider)qualifiedSourceConfigureVerifier(args sourcewriterlist.List[string],construct sourceAstProviderConfigConstructor)(*sourceSilFrontendConfig,bool){
 if x==nil||x.fp_==nil||!x.fp_.sourceParserMode||x.instance==nil||x.ver_!=x.instance||x.config_!=nil{return nil,false}
 if !x.instance.sourceParseCommandLine(args,construct){return nil,false}
 return x.instance.sourceConfigValue()
}
func(b *SilFrontendBase)sourceParseCommandLine(args sourcewriterlist.List[string],construct sourceAstProviderConfigConstructor)bool{
 if b.fp_==nil||!b.fp_.sourceParserMode||b.config_!=nil||!args.Known(){return false}
 self:=b.Self().(SilFrontend)
 provider,ok:=self.(interface{qualifiedSourceConfigureVerifier(sourcewriterlist.List[string],sourceAstProviderConfigConstructor)(*sourceSilFrontendConfig,bool)})
 if !ok{return false}
 c,known:=provider.qualifiedSourceConfigureVerifier(args,construct);if !known||!c.known(){return false}
 // Original _config assignment only after configureVerifier returns.
 b.sourceCLIConfig=c
 return true
}
func(b *SilFrontendBase)sourcePrepare(args sourcewriterlist.List[string],construct sourceAstProviderConfigConstructor)(bool,bool){
 if b.fp_==nil||!b.fp_.sourceParserMode||b.config_!=nil||!args.Known()||b.ver_==nil{return false,false}
 if _,known:=b.sourceStateFields();!known{return false,false}
 self:=b.Self().(SilFrontend)
 reporter:=self.Reporter()
 reporter.Report(NewCopyrightReport(b.ver_.Signature()))
 if !b.sourceParseCommandLine(args,construct){return false,false}
 c:=b.sourceCLIConfig
 if !c.known(){return false,false}
 if c.error.IsDefined(){
  // Original report receiver then signature then actual error.get+"."
  reporter=self.Reporter()
  signature:=b.ver_.Signature()
  err:=NewCliOptionError(c.error.Get()+".")
  errors:=sourcewriterlist.Literal[AbstractError](err)
  message,known:=newSourceFrontendInvalidArguments(signature,errors);if !known{return false,false}
  reporter.Report(message)
  b.appExitReason=ApplicationExitReason.COMMAND_LINE_ARGS_PARSE_FAILED()
  return false,true
 }
 exit,known:=c.shouldExit();if !known{return false,false}
 if exit{b.appExitReason=ApplicationExitReason.NOTHING_TO_BE_DONE();return false,true}
 deps,known:=c.dependencies.Apply();if !known{return false,false}
 if deps{
  reporter=self.Reporter()
  switch verifier:=b.ver_.(type){
  case *AstProvidingVerifier:if verifier==nil{return false,false}
  case *PAstProvidingVerifier:if verifier==nil{return false,false}
  default:return false,false
  }
  // Original AstProvidingVerifier.dependencies = Nil (Seq[Nothing]),
  // covariant canonical List directly, not native nil inference.
  actual:=sourcewriterlist.Nil[Dependency]()
  message,known:=newSourceFrontendExternalDeps(actual);if !known{return false,false}
  reporter.Report(message)
 }
 return true,true
}
