// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ViperAstProvider.scala23–55 selected actual Config constructor and
// AstProvidingVerifier.parseCommandLine. Source owner only, no native
// Config construction or projection into native getters.
package silver
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/sourcewriterlist")
func newSourceAstProviderConfig[F,P,U,R any](args sourcewriterlist.List[string],effects scallop.SourceScallopConcreteEffects,module func()(*scallop.SourceScallopPackageConverters[F,P,U,R],bool),convertCounterexample func(string)(CounterexampleModel,bool),validateFile func(string,string)(*scallop.SourceScallopValidationResult,bool),reflection func(*sourceSilFrontendConfig)(*scallop.SourceScallopReflectionWitness,bool))(*sourceSilFrontendConfig,bool){
 if !args.Known()||reflection==nil{return nil,false}
 // Original Config extends SilFrontendConfig(args,"ViperAstProviderConfig"),
 // then verify(). Actual reflection witness describes this most-derived
 // Config object; it is not a fabricated list of getters.
 c,known:=newSourceSilFrontendConfig(args,"ViperAstProviderConfig",effects,module,convertCounterexample,validateFile);if !known{return nil,false}
 if !c.root.Verify(func()(*scallop.SourceScallopReflectionWitness,bool){return reflection(c)}){return nil,false}
 return c,true
}
type sourceAstProviderConfigConstructor func(sourcewriterlist.List[string])(*sourceSilFrontendConfig,bool)
func(v *AstProvidingVerifier)sourceParseCommandLine(args sourcewriterlist.List[string],construct sourceAstProviderConfigConstructor)bool{
 if v==nil||v.config_!=nil||!args.Known()||construct==nil{return false}
 c,known:=construct(args);if !known||!c.known()||c.projectName!="ViperAstProviderConfig"{return false}
 same,known:=sourcewriterlist.Same(c.args,args);if !known||!same{return false}
 // Original var _config = new Config(args) assigns only after constructor.
 v.sourceConfig=c
 return true
}
func(v *AstProvidingVerifier)sourceConfigValue()(*sourceSilFrontendConfig,bool){
 if v==nil||v.config_!=nil||!v.sourceConfig.known(){return nil,false}
 return v.sourceConfig,true
}
