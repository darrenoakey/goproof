// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original common/config/package.scala Version primary and eager String.
package silicon
import("strings";"gobra-direct/viper/silver")
type sourceVersionOwner struct{self *Version;version,toString string;comparator *sourceVersionComparatorWitness}
func sourceNewVersion(text string)(*Version,bool){
 if _,k:=silver.SourceCauseStringEqual(text,text);!k{return nil,false}
 v:=&Version{version:text};v.sourceVersion=&sourceVersionOwner{self:v,version:text,toString:text};return v,true
}
func sourceVersionKnown(v *Version)bool{return v!=nil&&v.sourceVersion!=nil&&v.sourceVersion.self==v&&v.sourceVersion.version==v.version&&v.sourceVersion.toString==v.version}
func(v *Version)requireSourceVersion(){if !sourceVersionKnown(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Version owner unavailable"})}}
func sourceVersionPairMarked(v,w *Version)bool{return v!=nil&&v.sourceVersion!=nil||w!=nil&&w.sourceVersion!=nil}
func sourceVersionEqual(v,w *Version)(bool,bool){if !sourceVersionKnown(v)||!sourceVersionKnown(w){return false,false};return silver.SourceCauseStringEqual(v.sourceVersion.version,w.sourceVersion.version)}
func sourceVersionCaret(v,w *Version)(bool,bool){
 if !sourceVersionKnown(v)||!sourceVersionKnown(w){return false,false}
 // Original startsWith(s"$other.") using actual eager toString,
 // then independent overloaded == only on false branch.
 if strings.HasPrefix(v.sourceVersion.version,w.sourceVersion.toString+"."){return true,true}
 return sourceVersionEqual(v,w)
}
