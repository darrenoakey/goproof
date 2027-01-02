// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// SilFrontend.scala413–424 selected StringViperAstProvider inherited
// default backendTypeFormat=None and actual source consistency phase.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func(b *SilFrontendBase)sourceConsistencyCheck(input *Program)DefaultFrontend_Result{
 self:=b.Self().(SilFrontend)
 config,known:=sourceFrontendConfigValue(b);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend consistency config"})}
 if config!=nil{
  config,known=sourceFrontendConfigValue(b);if !known||config==nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend consistency config re-demand"})}
  value,known:=config.respectFunctionPrePermAmounts.Apply();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend consistency permission option"})}
  Consistency.SetFunctionPreconditionLegacyMode(value)
 }
 if _,known:=ScopedSourceProgramFieldsOf(input);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend consistency Program"})}
 errors,known:=sourceCheckTransitively(input,make(map[Node]bool))
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend consistency transitive check"})}
 // Actual source default getter after checkTransitively. Some backend
 // format needs the original backend consistency callbacks, held.
 format,ok:=self.(interface{ScopedSourceBackendTypeFormat(*SilFrontendBase)(sourceoption.Option[string],bool)})
 if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend backend format owner"})}
 option,known:=format.ScopedSourceBackendTypeFormat(b)
 if !known||!option.Known()||option.IsDefined(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend backend format"})}
 if errors.IsEmpty(){return newSourceFrontendSucc(input)}
 failure,known:=sourcewriterlist.CovariantView[*ConsistencyError,AbstractError](errors)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source frontend consistency errors"})}
 return sourceFrontendFailure(failure)
}
