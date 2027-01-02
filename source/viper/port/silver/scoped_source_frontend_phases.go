// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original SilFrontend.scala339–409 selected actual no-plugin phases.
// Source parser/resolver/translator hooks retain actual Options; ordinary
// nonempty plugin and reporter/native phase backing remain held.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
// IterableOps.WithFilter.map constructs independent filtered and Map
// views before the factory traverses. Physical Iterator backing held.
type sourceFrontendMessageWithFilter struct{source sourcewriterlist.List[*FastMessage];predicate func(*FastMessage)bool}
type sourceFrontendMessageFilterView struct{source sourcewriterlist.List[*FastMessage];predicate func(*FastMessage)bool}
type sourceFrontendMessageMapView[A any] struct{filtered *sourceFrontendMessageFilterView;mapValue func(*FastMessage)A}
func sourceFrontendMessageWithFilterMap[A any](v sourcewriterlist.List[*FastMessage],p func(*FastMessage)bool,f func(*FastMessage)A)sourcewriterlist.List[A]{
    withFilter:=&sourceFrontendMessageWithFilter{v,p}
    filtered:=&sourceFrontendMessageFilterView{withFilter.source,withFilter.predicate}
    mapped:=&sourceFrontendMessageMapView[A]{filtered,f}
    return sourcewriterlist.Collect(mapped.filtered.source,func(m *FastMessage)(A,bool){
        if !mapped.filtered.predicate(m){var no A;return no,false};return mapped.mapValue(m),true
    })
}
func sourceFrontendFailure(errors sourcewriterlist.List[AbstractError])DefaultFrontend_Result{
 result,known:=newSourceFrontendFail(errors);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend Fail"})};return result
}
func(b *SilFrontendBase)sourceParsingInner(input string,expand bool)DefaultFrontend_Result{
 self:=b.Self().(SilFrontend)
 state,known:=b.sourceStateFields();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend parsing state"})}
 file:=state.file.Get()
 result,known:=sourcePluginManagerBeforeParse(self.Plugins(),input,false)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend beforeParse"})}
 if result.IsEmpty(){
  errors,known:=sourcePluginManagerErrors(self.Plugins());if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend plugin errors"})};return sourceFrontendFailure(errors)
 }
 plugin:=sourceoption.Some(self.Plugins())
 parsed,known:=b.fp_.sourceParse(result.Get(),file,plugin,b.loader_,expand)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend parse"})}
 o,known:=sourcePProgramFields(parsed);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend parsed Program owner"})}
 if sourcewriterlist.Forall(o.errors,func(p ParseReport)bool{_,ok:=p.(*ParseWarning);return ok}){
    reporter:=self.Reporter()
    again,known:=sourcePProgramFields(parsed);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend parsing warnings"})}
    warning,known:=newSourceFrontendParsingWarnings(again.errors);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsing warning constructor"})}
    reporter.Report(warning)
    if !sourcePNodeInitProperties(parsed){panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend parser initProperties"})}
    return newSourceFrontendSucc(parsed)
 }
 again,known:=sourcePProgramFields(parsed);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsing errors"})}
 errors,known:=sourcewriterlist.CovariantView[ParseReport,AbstractError](again.errors)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsing errors covariance"})}
 return sourceFrontendFailure(errors)
}
func(b *SilFrontendBase)sourceSemanticAnalysis(input *PProgram)DefaultFrontend_Result{
 self:=b.Self().(SilFrontend)
 prepared,known:=sourcePluginManagerBeforeResolve(self.Plugins(),input)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend beforeResolve"})}
 if prepared.IsEmpty(){
  errors,known:=sourcePluginManagerErrors(self.Plugins());if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend plugin errors"})};return sourceFrontendFailure(errors)
 }
 p:=prepared.Get()
 resolver:=NewResolver(p)
 FrontendStateCache.SetResolver(resolver)
 FrontendStateCache.SetPprogram(p)
 respect:=true
 config,known:=sourceFrontendConfigValue(b);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend semantic config"})}
 if config!=nil{
  config,known=sourceFrontendConfigValue(b);if !known||config==nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend semantic config re-demand"})}
  value,known:=config.respectFunctionPrePermAmounts.Apply();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend semantic permission option"})}
  respect=!value
 }
 result,known:=sourceResolverRun(resolver,respect);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend resolver run"})}
 messages,known:=sourceResolverMessages(resolver);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend resolver messages"})}
 sorted,known:=sourceFastMessagingSort(messages);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend warning sort"})}
 // Original for-comprehension uses one deferred withFilter.map traversal.
 warnings:=sourceFrontendMessageWithFilterMap(sorted,func(m *FastMessage)bool{return !m.Error()},func(m *FastMessage)*TypecheckerWarning{return sourceDiagnosticReportRequired[*TypecheckerWarning](4,m.Label(),m.Pos())})
 if !warnings.IsEmpty(){
    reporter:=self.Reporter()
    message,known:=newSourceFrontendTypeWarnings(warnings);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend typecheck warnings"})}
    reporter.Report(message)
 }
 if result.IsDefined(){return newSourceFrontendSucc(result.Get())}
 // Independent original r.messages and sortmessages for errors.
 messages,known=sourceResolverMessages(resolver);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend resolver errors"})}
 sorted,known=sourceFastMessagingSort(messages);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend error sort"})}
 typed:=sourceFrontendMessageWithFilterMap(sorted,func(m *FastMessage)bool{return m.Error()},func(m *FastMessage)*TypecheckerError{return sourceDiagnosticReportRequired[*TypecheckerError](3,m.Label(),m.Pos())})
 errors,known:=sourcewriterlist.CovariantView[*TypecheckerError,AbstractError](typed);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend error covariance"})}
 return sourceFrontendFailure(errors)
}
func(b *SilFrontendBase)sourceTranslation(input *PProgram)DefaultFrontend_Result{
 self:=b.Self().(SilFrontend)
 prepared,known:=sourcePluginManagerBeforeTranslate(self.Plugins(),input)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend beforeTranslate"})}
 if prepared.IsEmpty(){
  errors,known:=sourcePluginManagerErrors(self.Plugins());if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend plugin errors"})};return sourceFrontendFailure(errors)
 }
 translator:=NewTranslator(prepared.Get(),self.AttachDependencyAnalysisInfo())
 FrontendStateCache.SetTranslator(translator)
 result,known:=translator.sourceTranslateOuter();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend Translator.translate"})}
 if result.IsDefined(){return newSourceFrontendSucc(result.Get())}
 if !sourceProgramListMatches(Consistency.sourceMessages,Consistency.messages){panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend translation messages"})}
 sorted,known:=sourceFastMessagingSort(Consistency.sourceMessages);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend translation error sort"})}
 typed:=sourcewriterlist.Map(sorted,func(m *FastMessage)*TypecheckerError{return sourceDiagnosticReportRequired[*TypecheckerError](3,m.Label(),m.Pos())})
 errors,known:=sourcewriterlist.CovariantView[*TypecheckerError,AbstractError](typed);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend translation error covariance"})}
 return sourceFrontendFailure(errors)
}
