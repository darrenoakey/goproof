// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original SilFrontend.scala120–147 source initial default plugins
// Seq and initial nonempty plugin argument, not an empty substitute.
package silver
import("strings";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceSilFrontendDefaultPluginNames(refute string)sourcewriterlist.List[string]{
 return sourcewriterlist.Literal(
 "viper.silver.plugin.standard.adt.AdtPlugin",
 "viper.silver.plugin.standard.termination.TerminationPlugin",
 "viper.silver.plugin.standard.predicateinstance.PredicateInstancePlugin",
 refute)
}
func sourceSilFrontendPluginNameJoin(names sourcewriterlist.List[string])string{
 if !names.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual default plugin name List"})}
 var out strings.Builder;first:=true
 names.Each(func(n string){if !first{out.WriteString(":")};first=false;out.WriteString(n)})
 return out.String()
}
func sourceSilFrontendInitialPluginArg(names sourcewriterlist.List[string])(sourceoption.Option[string],bool){
 if !names.Known(){return sourceoption.Option[string]{},false}
 // Actual original Seq() empty extractor or Some(nonempty.mkString(":")).
 if names.IsEmpty(){return sourceoption.None[string](),true}
 return sourceoption.Some(sourceSilFrontendPluginNameJoin(names)),true
}
