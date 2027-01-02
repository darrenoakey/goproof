// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Identifiers.scala SuffixedIdentifier primary/eager name and String.
package silicon
import "gobra-direct/viper/silver"
type sourceSuffixedIdentifierOwner struct{self *SuffixedIdentifier;prefix Identifier;separator,suffix,name,toString string}
type sourceSuffixedIdentifierEffects struct{self *sourceSuffixedIdentifierEffects;companion,simpleCompanion func()bool}
func(w *sourceSuffixedIdentifierEffects)known()bool{return w!=nil&&w.self==w&&w.companion!=nil&&w.simpleCompanion!=nil}
func sourceIdentifierStringValue(id Identifier)(string,bool){switch x:=id.(type){case *SimpleIdentifier:if sourceSimpleIdentifierKnown(x){return x.sourceSimple.toString,true};case *SortBasedIdentifier:if sourceSortBasedIdentifierKnown(x){return x.sourceSortBased.toString,true};case *SuffixedIdentifier:if sourceSuffixedIdentifierKnown(x){return x.sourceSuffixed.toString,true}};return "",false}
func sourceSuffixedIdentifierKnown(x *SuffixedIdentifier)bool{
 if x==nil||x.sourceSuffixed==nil{return false};o:=x.sourceSuffixed
 if o.self!=x||o.prefix!=x.prefix||o.separator!=x.separator||o.suffix!=x.suffix||o.name!=x.name||o.toString!=x.name{return false}
 switch p:=o.prefix.(type){case *SimpleIdentifier:return sourceSimpleIdentifierKnown(p);case *SortBasedIdentifier:return sourceSortBasedIdentifierKnown(p)};return false
}
func sourceNewSuffixedIdentifier(prefix Identifier,separator,suffix string)(*SuffixedIdentifier,bool){
 // Original constructor primary fields then assert !SuffixedIdentifier,
 // before the actual prefix.toString interpolation and eager String.
 x:=&SuffixedIdentifier{prefix:prefix,separator:separator,suffix:suffix}
 if _,nested:=prefix.(*SuffixedIdentifier);nested{return nil,false}
 switch p:=prefix.(type){case *SimpleIdentifier:if !sourceSimpleIdentifierKnown(p){return nil,false};case *SortBasedIdentifier:if !sourceSortBasedIdentifierKnown(p){return nil,false};default:return nil,false}
 text,k:=sourceIdentifierStringValue(prefix);if !k{return nil,false};name:=text+separator+suffix;if _,k:=silver.SourceCauseStringEqual(name,name);!k{return nil,false}
 x.name=name;x.sourceSuffixed=&sourceSuffixedIdentifierOwner{x,prefix,separator,suffix,name,name};return x,true
}
func sourceSuffixedIdentifierFromString(prefix,separator,suffix string,w *sourceSuffixedIdentifierEffects)(*SuffixedIdentifier,bool){
 if !w.known()||!w.companion(){return nil,false};return sourceSuffixedIdentifierStringBody(prefix,separator,suffix,w)
}
func sourceSuffixedIdentifierStringBody(prefix,separator,suffix string,w *sourceSuffixedIdentifierEffects)(*SuffixedIdentifier,bool){
 if !w.known()||!w.companion()||!w.simpleCompanion(){return nil,false}
 // Original companion receiver for the overload, independent inner
 // case-class apply receiver, then actual fresh SimpleIdentifier.
 id,k:=sourceNewSimpleIdentifier(prefix);if !k{return nil,false};return sourceNewSuffixedIdentifier(id,separator,suffix)
}
func(x *SuffixedIdentifier)requireSourceSuffixed(){if !sourceSuffixedIdentifierKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SuffixedIdentifier owner unavailable"})}}
func(x *SuffixedIdentifier)requireOrdinarySuffixed(){if x.sourceSuffixed!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SuffixedIdentifier native copy/product held"})}}
func sourceIdentifierWithSuffix(id Identifier,separator,suffix string,w *sourceSuffixedIdentifierEffects)(*SuffixedIdentifier,bool){
 if !w.known(){return nil,false}
 switch x:=id.(type){
 case *SimpleIdentifier:if !sourceSimpleIdentifierKnown(x){return nil,false};return sourceSuffixedIdentifierFromString(x.name,separator,suffix,w)
 case *SuffixedIdentifier:
  if !sourceSuffixedIdentifierKnown(x){return nil,false}
  // Original copy uses default prefix and direct constructor, not companion.
  return sourceNewSuffixedIdentifier(x.sourceSuffixed.prefix,separator,suffix)
 case *SortBasedIdentifier:
  if !sourceSortBasedIdentifierKnown(x)||!w.companion(){return nil,false};return sourceNewSuffixedIdentifier(x,separator,suffix)
 }
 return nil,false
}
