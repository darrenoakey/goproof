// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala SortWrapperId and Identifiers.scala SortBasedIdentifier.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceSortBasedIdentifierOwner struct{self *SortBasedIdentifier;template,name,toString string;sorts sourcewriterlist.List[Sort]}
type sourceSortWrapperIdEffects struct{
 self *sourceSortWrapperIdEffects
 module func(*SortWrapperIdT)bool
 sortBasedCompanion func()bool
 format func(string,sourcewriterlist.List[Sort])(string,bool) // actual original Scala StringOps.format / Java Formatter demand
}
func(w *sourceSortWrapperIdEffects)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.sortBasedCompanion!=nil&&w.format!=nil}
func sourceSortBasedIdentifierKnown(x *SortBasedIdentifier)bool{
 if x==nil||x.sourceSortBased==nil{return false};o:=x.sourceSortBased
 if o.self!=x||o.template!=x.template||o.name!=x.name||o.toString!=x.name||!o.sorts.Known()||len(x.sorts)!=o.sorts.Len(){return false}
 i:=0;return sourcewriterlist.Forall(o.sorts,func(s Sort)bool{same:=sourceSortKnown(s)&&s==x.sorts[i];i++;return same})
}
func sourceNewSortBasedIdentifier(template string,sorts sourcewriterlist.List[Sort],w *sourceSortWrapperIdEffects)(Identifier,bool){
 if !w.known()||!sorts.Known()||!sourcewriterlist.Forall(sorts,sourceSortKnown){return nil,false}
 // Original case class primary fields then eager template.format(sorts:_*)
 // and eager toString=name. Physical formatter remains actual witness.
 x:=&SortBasedIdentifier{template:template,sorts:sorts.Values()}
 name,k:=w.format(template,sorts);if !k{return nil,false};if _,k:=silver.SourceCauseStringEqual(name,name);!k{return nil,false};x.name=name
 x.sourceSortBased=&sourceSortBasedIdentifierOwner{x,template,name,name,sorts};return x,true
}
func sourceSortWrapperIdentifier(from,to Sort,w *sourceSortWrapperIdEffects)(Identifier,bool){
 if !w.known()||!sourceSortKnown(from)||!sourceSortKnown(to)||!w.module(SortWrapperId)||!w.sortBasedCompanion(){return nil,false}
 // Original SortBasedIdentifier companion receiver then template and actual Seq.
 return sourceNewSortBasedIdentifier("$SortWrappers.%sTo%s",sourcewriterlist.Literal(from,to),w)
}
func(x *SortBasedIdentifier)requireSourceSortBased(){if !sourceSortBasedIdentifierKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortBasedIdentifier owner unavailable"})}}
func(x *SortBasedIdentifier)requireOrdinarySortBased(){if x.sourceSortBased!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortBasedIdentifier native product/copy held"})}}
