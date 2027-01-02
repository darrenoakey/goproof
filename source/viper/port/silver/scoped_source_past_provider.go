// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// ViperPAstProvider.scala20–97 original source two phases,
// actual Config constructor and selected result source owner.
package silver
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func newSourcePAstProviderConfig[F,P,U,R any](args sourcewriterlist.List[string],effects scallop.SourceScallopConcreteEffects,module func()(*scallop.SourceScallopPackageConverters[F,P,U,R],bool),convertCounterexample func(string)(CounterexampleModel,bool),validateFile func(string,string)(*scallop.SourceScallopValidationResult,bool),reflection func(*sourceSilFrontendConfig)(*scallop.SourceScallopReflectionWitness,bool))(*sourceSilFrontendConfig,bool){
 if !args.Known()||reflection==nil{return nil,false}
 c,known:=newSourceSilFrontendConfig(args,"ViperPAstProviderConfig",effects,module,convertCounterexample,validateFile);if !known{return nil,false}
 if !c.root.Verify(func()(*scallop.SourceScallopReflectionWitness,bool){return reflection(c)}){return nil,false}
 return c,true
}
func(v *PAstProvidingVerifier)sourceParseCommandLine(args sourcewriterlist.List[string],construct sourceAstProviderConfigConstructor)bool{
 if v==nil||v.config_!=nil||!args.Known()||construct==nil{return false}
 c,known:=construct(args);if !known||!c.known()||c.projectName!="ViperPAstProviderConfig"{return false}
 same,known:=sourcewriterlist.Same(c.args,args);if !known||!same{return false}
 v.sourceConfig=c;return true
}
func(v *PAstProvidingVerifier)sourceConfigValue()(*sourceSilFrontendConfig,bool){
 if v==nil||v.config_!=nil||!v.sourceConfig.known(){return nil,false}
 return v.sourceConfig,true
}
func(x *ViperPAstProvider)qualifiedSourceConfigureVerifier(args sourcewriterlist.List[string],construct sourceAstProviderConfigConstructor)(*sourceSilFrontendConfig,bool){
 if x==nil||x.fp_==nil||!x.fp_.sourceParserMode||x.instance==nil||x.ver_!=x.instance||x.config_!=nil{return nil,false}
 if !x.instance.sourceParseCommandLine(args,construct){return nil,false}
 return x.instance.sourceConfigValue()
}
func(x *ViperPAstProvider)sourceFrontendPhases()(sourcewriterlist.List[*Phase],bool,bool){
 v:=x.sourcePhaseOverride
 if !v.Known(){return v,x.sourceDefaultPhaseSelf!=nil,false}
 if _,marked,k:=x.DefaultPhasesBase.sourceFrontendPhases();!marked||!k{return v,true,false}
 if _,k:=x.DefaultFrontendBase.sourceStateFields();!k{return v,true,false}
 return v,true,sourceProgramListMatches(v,x.phasesOverride)&&sourceProgramListMatches(v,[]*Phase{x.parsingPhase,x.semanticAnalysisPhase})
}
func(x *ViperPAstProvider)sourcePAstProviderResult()VerificationResult{
 o,known:=x.sourceStateFields();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ViperPAstProvider result"})}
 if o.errors.IsEmpty(){
  if x.State().Id()<DefaultStates.SemanticAnalysis().Id(){panic(rt.NewIllegalArgumentException("requirement failed"))}
  return Success
 }
 result,known:=sourceNewVerificationFailure(o.errors);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ViperPAstProvider Failure"})}
 return result
}
