// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilFrontendConfig.scala21–207 selected original source
// constructor options, independent validation and final banner.
package silver
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceSilFrontendConfig struct{
 self *sourceSilFrontendConfig
 root *scallop.SourceScallopRoot
 args sourcewriterlist.List[string]
 projectName string
 sourceValidateFile func(string,string)(*scallop.SourceScallopValidationResult,bool)
 error sourceoption.Option[string]
 exit,printHelp bool
 parseOnly *scallop.SourceScallopOption[bool]
 file *scallop.SourceScallopOption[string]
 dependencies,noTiming *scallop.SourceScallopOption[bool]
 selectOption *scallop.SourceScallopOption[string]
 ignoreFile,disableCaching,ideModeAdvanced,enableSmokeDetection,disableDefaultPlugins *scallop.SourceScallopOption[bool]
 plugin *scallop.SourceScallopOption[string]
 counterexample *scallop.SourceScallopOption[CounterexampleModel]
 disableTerminationPlugin,disableAdtPlugin,assumeInjectivityOnInhale,respectFunctionPrePermAmounts,submitForEvaluation,reportPartialResults *scallop.SourceScallopOption[bool]
}
func sourceSilConfigFlag(r *scallop.SourceScallopRoot,name,descr string,hidden bool)(*scallop.SourceScallopOption[bool],bool){
 defaultValue:=func()(sourceoption.Option[bool],bool){return sourceoption.Some(false),true}
 validate:=func(bool)(bool,bool){return true,true}
 conv,known:=r.BoolConverter();if !known{return nil,false}
 return scallop.SourceScallopExplicitOption(r,name,0,descr,defaultValue,validate,false,"arg",hidden,true,conv)
}
func sourceSilConfigString(r *scallop.SourceScallopRoot,name,descr string,hidden bool)(*scallop.SourceScallopOption[string],bool){
 defaultValue:=func()(sourceoption.Option[string],bool){return sourceoption.None[string](),true}
 validate:=func(string)(bool,bool){return true,true}
 conv,known:=r.StringConverter();if !known{return nil,false}
 return scallop.SourceScallopExplicitOption(r,name,0,descr,defaultValue,validate,false,"arg",hidden,true,conv)
}
func newSourceSilFrontendConfig[F,P,U,R any](args sourcewriterlist.List[string],projectName string,effects scallop.SourceScallopConcreteEffects,module func()(*scallop.SourceScallopPackageConverters[F,P,U,R],bool),convertCounterexample func(string)(CounterexampleModel,bool),validateFile func(string,string)(*scallop.SourceScallopValidationResult,bool))(*sourceSilFrontendConfig,bool){
 if !args.Known()||module==nil||convertCounterexample==nil||validateFile==nil{return nil,false}
 // Original concrete ScallopConf superclass precedes SilFrontendConfig
 // fields. Package implicit converter first demand remains by thunk.
 root,known:=scallop.NewSourceScallopRoot(args,effects,module);if !known{return nil,false}
 c:=&sourceSilFrontendConfig{root:root,args:args,projectName:projectName,sourceValidateFile:validateFile};c.self=c
 c.error=sourceoption.None[string]()
 c.exit=false;c.printHelp=false
 c.parseOnly,known=sourceSilConfigFlag(root,"parseOnly","Exit right after parsing the program",true);if !known{return nil,false}
 fileValidator:=func(string)(bool,bool){return true,true}
 fileDefault:=func()(sourceoption.Option[string],bool){return sourceoption.None[string](),true}
 stringConv,known:=root.StringConverter();if !known{return nil,false}
 c.file,known=scallop.SourceScallopExplicitTrailing(root,"file","The file to verify.",fileValidator,true,fileDefault,false,stringConv);if !known{return nil,false}
 c.dependencies,known=sourceSilConfigFlag(root,"dependencies","Print full information about dependencies.",true);if !known{return nil,false}
 c.noTiming,known=sourceSilConfigFlag(root,"no-timing","Don't display timing information",true);if !known{return nil,false}
 c.selectOption,known=sourceSilConfigString(root,"select","Selects specific Viper methods, functions and predicates to be be verified along with the necessary "+
 "dependencies. All other parts of the given Viper program will be ignored. "+
 "The expected format is a list of method/function/predicate names separated by commas, e.g., name1,name2,name3.",true);if !known{return nil,false}
 c.ignoreFile,known=sourceSilConfigFlag(root,"ignoreFile","Ignore the file (in particular, don't check that it can actually be read).",true);if !known{return nil,false}
 c.disableCaching,known=sourceSilConfigFlag(root,"disableCaching","Used for ViperServer. Cache verification errors to speed up the"+"verification process",true);if !known{return nil,false}
 c.ideModeAdvanced,known=sourceSilConfigFlag(root,"ideModeAdvanced","Used for symbolic execution debugging in ViperIDE. Produce the symbolic execution "+"log report.",true);if !known{return nil,false}
 c.enableSmokeDetection,known=sourceSilConfigFlag(root,"enableSmokeDetection","Enable smoke detection (if enabled, refute false statements are inserted in the code in order to detect unsound specifications).",false);if !known{return nil,false}
 c.disableDefaultPlugins,known=sourceSilConfigFlag(root,"disableDefaultPlugins","Deactivate all default plugins.",true);if !known{return nil,false}
 c.plugin,known=sourceSilConfigString(root,"plugin","Load plugin(s) with given class name(s). Several plugins can be separated by ':'. "+"The fully qualified class name of the plugin should be specified.",false);if !known{return nil,false}
 modelDescr:=
 "Return counterexample for errors. Pass 'resolved' for the human-readable backend-independent "+
 "counterexample (heap resources bound to their AST nodes), or 'raw' for the backend-independent "+
 "counterexample with heap resources keyed by backend-internal identifiers. The following are legacy "+
 "formats: 'native' for returning the native model from the backend, 'variables' for returning a model "+
 "of all local Viper variables, and 'mapped' (only available on Silicon) for returning a model with Ref "+
 "variables resolved to object-like structures."
 modelDefault:=func()(sourceoption.Option[CounterexampleModel],bool){return sourceoption.None[CounterexampleModel](),true}
 modelValidator:=func(CounterexampleModel)(bool,bool){return true,true}
 modelConverter,known:=scallop.SourceScallopSingleConverter(convertCounterexample);if !known{return nil,false}
 c.counterexample,known=scallop.SourceScallopExplicitOption(root,"counterexample",0,modelDescr,modelDefault,modelValidator,false,"arg",false,true,modelConverter);if !known{return nil,false}
 c.disableTerminationPlugin,known=sourceSilConfigFlag(root,"disableTerminationPlugin","Disable the termination plugin, which adds termination checks to functions, "+"methods and loops.",true);if !known{return nil,false}
 c.disableAdtPlugin,known=sourceSilConfigFlag(root,"disableAdtPlugin","Disable the ADT plugin, which adds support for ADTs as a built-in type.",true);if !known{return nil,false}
 c.assumeInjectivityOnInhale,known=sourceSilConfigFlag(root,"assumeInjectivityOnInhale","Assumes injectivity of the receiver expression when inhaling quantified permissions, instead of checking it.",false);if !known{return nil,false}
 c.respectFunctionPrePermAmounts,known=sourceSilConfigFlag(root,"respectFunctionPrePermAmounts","Respects precise permission amounts in function preconditions instead of only checking read access.",false);if !known{return nil,false}
 c.submitForEvaluation,known=sourceSilConfigFlag(root,"submitForEvaluation","Whether to allow storing the current program for future evaluation.",false);if !known{return nil,false}
 c.reportPartialResults,known=sourceSilConfigFlag(root,"reportPartialResults","Whether to report partial verification success and failure for individual members and branches via the StdIOReporter.",false);if !known{return nil,false}
 if !scallop.SourceScallopValidate2(root,c.file,c.ignoreFile,func(file sourceoption.Option[string],ignore sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
  // Original pattern function constructs actual Option pair then matches.
  pair:=&struct{file sourceoption.Option[string];ignore sourceoption.Option[bool]}{file,ignore}
  if pair.ignore.IsDefined()&&pair.ignore.Get(){return scallop.SourceScallopValidationRight(),true}
  if pair.file.IsDefined(){
   filepath:=pair.file.Get()
   name,known:=c.file.Name();if !known{return nil,false}
   return validateFile(name,filepath)
  }
  return nil,false // original sys.error formatter held
 }){return nil,false}
 // Original stripMargin of this exact literal; source String backing held.
 banner:="Usage: "+c.projectName+" [options] <file>

Options:"
 if !root.Banner(banner){return nil,false}
 return c,true
}
func(c *sourceSilFrontendConfig)known()bool{return c!=nil&&c.self==c&&c.root.Known()&&c.args.Known()&&c.error.Known()}
func(c *sourceSilFrontendConfig)shouldExit()(bool,bool){
 if !c.known(){return false,false}
 if c.printHelp{return true,true}
 opt,known:=c.parseOnly.ToOption();if !known{return false,false}
 if opt.IsDefined(){return opt.Get(),true}
 return c.exit,true
}
