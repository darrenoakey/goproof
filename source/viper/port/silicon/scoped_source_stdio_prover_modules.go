// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Z3ProverStdIO/Cvc5ProverStdIO companion ordered eager vals.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceStdIOProverModule struct{
 self any;witness *sourceStdIOProverModuleWitness;seal *sourceStdIOProverModuleSeal
 name string;minVersion *Version;maxVersion sourceoption.Option[*Version];environment string
 dependencies sourcewriterlist.List[*silver.DefaultDependency]
 staticPreamble string;startUpArgs,randomizeSeedsOptions sourcewriterlist.List[string]
}
type sourceStdIOProverModuleSeal struct{owner *sourceStdIOProverModule;name,environment,staticPreamble string;minVersion *Version;maxVersion sourceoption.Option[*Version];dependencies sourcewriterlist.List[*silver.DefaultDependency];startUpArgs,randomizeSeedsOptions sourcewriterlist.List[string]}
type sourceStdIOProverModuleWitness struct{
 self *sourceStdIOProverModuleWitness
 access func(any)(firstInitialization,known bool)
 versionCompanion func()bool
 dependencyCompanion func()bool
}
func(w *sourceStdIOProverModuleWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.versionCompanion!=nil&&w.dependencyCompanion!=nil}
func sourceStdIOProverModuleKnown(o *sourceStdIOProverModule)bool{
 if o==nil||!o.witness.known()||!sourceVersionKnown(o.minVersion)||!o.maxVersion.Known()||!o.maxVersion.IsEmpty()||!o.dependencies.Known()||o.dependencies.Len()!=1||!silver.ScopedSourceDefaultDependencyKnown(o.dependencies.Head())||!o.startUpArgs.Known()||!o.randomizeSeedsOptions.Known(){return false}
 s:=o.seal;if s==nil||s.owner!=o||s.name!=o.name||s.environment!=o.environment||s.staticPreamble!=o.staticPreamble||s.minVersion!=o.minVersion||!sourceoption.Same(s.maxVersion,o.maxVersion){return false}
 dep,k:=sourcewriterlist.Same(s.dependencies,o.dependencies);if !k||!dep{return false};startup,k:=sourcewriterlist.Same(s.startUpArgs,o.startUpArgs);if !k||!startup{return false};seeds,k:=sourcewriterlist.Same(s.randomizeSeedsOptions,o.randomizeSeedsOptions);if !k||!seeds{return false}
 switch x:=o.self.(type){case *Z3ProverStdIOObjT:return x==Z3ProverStdIOObj&&x.sourceModule==o&&o.name=="Z3";case *Cvc5ProverStdIOObjT:return x==Cvc5ProverStdIOObj&&x.sourceModule==o&&o.name=="cvc5"};return false
}
func sourceStdIOProverModuleValue(kind string,w *sourceStdIOProverModuleWitness)(*sourceStdIOProverModule,bool){
 if !w.known(){return nil,false}
 var self any;var old *sourceStdIOProverModule
 switch kind{case "Z3":self=Z3ProverStdIOObj;old=Z3ProverStdIOObj.sourceModule;case "cvc5":self=Cvc5ProverStdIOObj;old=Cvc5ProverStdIOObj.sourceModule;default:return nil,false}
 first,k:=w.access(self);if !k{return nil,false}
 if first{
  if old!=nil{return nil,false}
  o:=&sourceStdIOProverModule{self:self,witness:w,name:kind}
  // Original minVersion case companion before fresh Version, then None,
  // exeEnvironmentalVariable, dependency case companion/version field,
  // actual singleton Seq, staticPreamble, startup and randomize Seqs.
  if !w.versionCompanion(){return nil,false};version:="4.5.0";if kind=="cvc5"{version="1.0.0"}
  min,k:=sourceNewVersion(version);if !k{return nil,false};o.minVersion=min;o.maxVersion=sourceoption.None[*Version]()
  location:="https://github.com/Z3Prover/z3";if kind=="Z3"{o.environment="Z3_EXE"}else{o.environment="CVC5_EXE";location="https://github.com/cvc5/cvc5"}
  if !w.dependencyCompanion(){return nil,false};dep,k:=silver.ScopedSourceNewDefaultDependency(kind,o.minVersion.Version(),location);if !k{return nil,false};o.dependencies=sourcewriterlist.Literal(dep)
  if kind=="Z3"{
   o.staticPreamble="/z3config.smt2";o.startUpArgs=sourcewriterlist.Literal("-smt2","-in");o.randomizeSeedsOptions=sourcewriterlist.Literal("sat.random_seed","nlsat.seed","fp.spacer.random_seed","smt.random_seed","sls.random_seed")
  }else{
   o.staticPreamble="/cvc5config.smt2";o.startUpArgs=sourcewriterlist.Literal("--lang=smt2.6");o.randomizeSeedsOptions=sourcewriterlist.Literal("seed","sat-random-seed")
  }
  o.seal=&sourceStdIOProverModuleSeal{owner:o,name:o.name,environment:o.environment,staticPreamble:o.staticPreamble,minVersion:o.minVersion,maxVersion:o.maxVersion,dependencies:o.dependencies,startUpArgs:o.startUpArgs,randomizeSeedsOptions:o.randomizeSeedsOptions}
  switch x:=self.(type){case *Z3ProverStdIOObjT:x.sourceModule=o;case *Cvc5ProverStdIOObjT:x.sourceModule=o};old=o
 }
 if !sourceStdIOProverModuleKnown(old)||old.witness!=w{return nil,false};return old,true
}
func sourceStdIOProverModuleNativeGuard(o *sourceStdIOProverModule){if o!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source StdIO prover module native entry held"})}}
