// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// SilFrontend.scala197–236 selected actual execute with retained
// source argument List and loader Option. CLI Scallop internals held.
package silver
import(
 "fmt"
 "strings"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func sourceFrontendCommandLine(args sourcewriterlist.List[string])string{
 if !args.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend command args"})}
 var out strings.Builder;first:=true
 args.Each(func(s string){if !first{out.WriteString(" ")};first=false;out.WriteString(s)})
 return out.String()
}
// Opaque actual source CLI/Java Paths provider. Construction alone
// does not demand either original callback.
type ScopedSourceFrontendExecution struct{
 self *ScopedSourceFrontendExecution
 construct sourceAstProviderConfigConstructor
 pathsGet func(string,[]string)(*rt.Path,bool)
}
func newSourceFrontendExecution(construct sourceAstProviderConfigConstructor,pathsGet func(string,[]string)(*rt.Path,bool))(*ScopedSourceFrontendExecution,bool){
 if construct==nil||pathsGet==nil{return nil,false}
 x:=&ScopedSourceFrontendExecution{construct:construct,pathsGet:pathsGet};x.self=x;return x,true
}
func sourceFrontendExecutionKnown(x *ScopedSourceFrontendExecution)bool{return x!=nil&&x.self==x&&x.construct!=nil&&x.pathsGet!=nil}
func(b *SilFrontendBase)ExecuteScopedSource(args sourcewriterlist.List[string],loader sourceoption.Option[FileLoader],bindings ...*ScopedSourceFrontendExecution){
 if b.fp_==nil||!b.fp_.sourceParserMode||!args.Known()||!loader.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend execute"})}
 if _,known:=b.sourceStateFields();!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend execute state"})}
 self:=b.Self().(SilFrontend)
 self.SetStartTime()
 b.ver_=self.CreateVerifier(sourceFrontendCommandLine(args))
 if loader.IsDefined(){b.loader_=loader.Get()}
 // Actual selected source prepare after original loader assignment.
 var binding *ScopedSourceFrontendExecution
 if len(bindings)==1{binding=bindings[0]}
 if !sourceFrontendExecutionKnown(binding){panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend execute CLI/Paths witness"})}
 ready,known:=b.sourcePrepare(args,binding.construct);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend prepare"})}
 if !ready{return}
 self.Init(self.Ver_())
 pluginErr:=func()(pluginErr PluginException){
    defer func(){if r:=recover();r!=nil{if pe,ok:=r.(PluginException);ok{pluginErr=pe}else{panic(r)}}}()
    // Original _config.file() actual retained source option then
    // Java Paths.get(first, empty varargs array) before reset.
    config,known:=sourceFrontendConfigValue(b);if !known||config==nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend execute file config"})}
    file,known:=config.file.Apply();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend file option"})}
    path,known:=binding.pathsGet(file,make([]string,0));if !known||path==nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend Paths.get"})}
    self.Reset3(path)
    return nil
 }()
 if pluginErr!=nil{
    self.Reporter().Report(NewExceptionReport(pluginErr))
    b.appExitReason=ApplicationExitReason.ISSUE_WITH_PLUGINS();return
 }
 func(){
    defer func(){if r:=recover();r!=nil{if md,ok:=r.(*MissingDependencyException);ok{
       fmt.Println("Missing dependency exception: "+md.Msg())
       self.Reporter().Report(NewMissingDependencyReport(md.Msg()))
    }else{panic(r)}}}()
    self.RunAllPhases()
    self.Finish()
 }()
}
