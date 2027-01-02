// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DependencyAnalyzer.extractEnableAnalysisFromInfo selected
// actual source annotation and ASCII StringOps.toBooleanOption.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver")
type sourceDependencyEnableEffects struct{self *sourceDependencyEnableEffects;analyzerModule,annotationModule,classTag,stringParsers func()bool}
func(w *sourceDependencyEnableEffects)known()bool{return w!=nil&&w.self==w&&w.analyzerModule!=nil&&w.annotationModule!=nil&&w.classTag!=nil&&w.stringParsers!=nil}
func sourceDependencyAsciiIgnoreCase(s,target string)(bool,bool){
    for i:=range s{if s[i]>=128{return false,false}}
    if len(s)!=len(target){return false,true}
    for i:=0;i<len(s);i++{c:=s[i];if c>='A'&&c<='Z'{c+=32};if c!=target[i]{return false,true}}
    return true,true
}
func sourceDependencyExtractEnableFromInfo(info silver.Info,w *sourceDependencyEnableEffects)(sourceoption.Option[bool],bool){
    no:=sourceoption.None[bool]()
    if !w.known()||!w.annotationModule(){return no,false}
    text,found,k:=silver.ScopedSourceDependencyAnnotationHead(info,"enableDependencyAnalysis",w.classTag);if !k{return no,false}
    if !found{return no,true}
    if !w.stringParsers(){return no,false}
    yes,k:=sourceDependencyAsciiIgnoreCase(text,"true");if !k{return no,false};if yes{return sourceoption.Some(true),true}
    yes,k=sourceDependencyAsciiIgnoreCase(text,"false");if !k{return no,false};if yes{return sourceoption.Some(false),true}
    return no,true
}
