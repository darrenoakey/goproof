// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original TermToSMTLib2Converter.doRender(Sort), selected actual owners.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceSMTSortRenderEffects struct{
 self *sourceSMTSortRenderEffects;converter *TermToSMTLib2Converter
 modules *sourceAtomicSortModuleWitness
 specialModules *sourceSpecialSortModuleWitness
 formatStrings func(string,sourcewriterlist.List[string])(string,bool) // actual original StringOps.format after strict sort rendering
}
func(w *sourceSMTSortRenderEffects)known(x *TermToSMTLib2Converter)bool{return w!=nil&&w.self==w&&w.converter==x&&sourceSMTTermConverterKnown(x)&&w.modules!=nil&&w.modules.self==w.modules&&w.modules.access!=nil&&w.specialModules.known()}
func sourceSMTBindSortRender(x *TermToSMTLib2Converter,w *sourceSMTSortRenderEffects)bool{if !w.known(x)||x.sourceSMT.sortRender!=nil{return false};x.sourceSMT.sortRender=w;return true}
func sourceSMTStableSortMatch(w *sourceSMTSortRenderEffects,kind string,sort Sort)(bool,bool){
 stable,k:=sourceAtomicSort(kind,w.modules);if !k{return false,false};return sourceSortEqual(stable,sort)
}
func sourceSMTDocText(text string)(*silver.SourcePrettyDoc,bool){return silver.ScopedSourcePrettyText(text)}
func sourceSMTDocAppend(doc *silver.SourcePrettyDoc,text string)(*silver.SourcePrettyDoc,bool){right,k:=sourceSMTDocText(text);if !k{return nil,false};return silver.ScopedSourcePrettyConcat(doc,right)}
func sourceSMTRenderIdentifier(x *TermToSMTLib2Converter,id Identifier,sanitize bool)(string,bool){
 if !sourceSMTTermConverterKnown(x){return "",false};var repr string
 switch a:=id.(type){
 case *SimpleIdentifier:if !sourceSimpleIdentifierKnown(a){return "",false};repr=a.sourceSimple.name
 case *SuffixedIdentifier:
  if !sourceSuffixedIdentifierKnown(a){return "",false};o:=a.sourceSuffixed
  prefix,k:=sourceSMTRenderIdentifier(x,o.prefix,false);if !k{return "",false};repr=prefix+o.separator+o.suffix
 case *SortBasedIdentifier:
  if !sourceSortBasedIdentifierKnown(a)||x.sourceSMT.sortRender==nil||x.sourceSMT.sortRender.formatStrings==nil{return "",false};o:=a.sourceSortBased
  // Original complete sorts.map(convert) before actual formatter,
  // not the eager identifier name computed from Sort.toString.
  strings,k:=sourcewriterlist.MapQualified(o.sorts,func(s Sort)(string,bool){return sourceSMTConvertSort(x,s,false)});if !k{return "",false}
  repr,k=x.sourceSMT.sortRender.formatStrings(o.template,strings);if !k{return "",false}
 default:return "",false
 }
 if sanitize{return sourceSMTConverterSanitize(x,repr)};return repr,true
}
func sourceSMTDoRenderSort(x *TermToSMTLib2Converter,sort Sort,alwaysSanitize bool,w *sourceSMTSortRenderEffects)(*silver.SourcePrettyDoc,bool){
 if !w.known(x)||x.sourceSMT.sortRender!=w||!sourceSortKnown(sort){return nil,false}
 // Original ordered stable module pattern receiver and equality demands.
 for _,entry:=range []struct{kind,text string}{{"Int","Int"},{"Bool","Bool"},{"Perm","$Perm"},{"Snap","$Snap"},{"Ref","$Ref"}}{
  same,k:=sourceSMTStableSortMatch(w,entry.kind,sort);if !k{return nil,false};if same{return sourceSMTDocText(entry.text)}
 }
 if owner,k:=sourceCompositeSortFields(sort);k{
  switch owner.kind{
  case "Map":
   doc,k:=sourceSMTDocText("Map");if !k{return nil,false};doc,k=sourceSMTDocAppend(doc,"<");if !k{return nil,false}
   key,k:=sourceSMTDoRenderSort(x,owner.first,true,w);if !k{return nil,false};doc,k=silver.ScopedSourcePrettyConcat(doc,key);if !k{return nil,false}
   doc,k=sourceSMTDocAppend(doc,"~_");if !k{return nil,false};value,k:=sourceSMTDoRenderSort(x,owner.second,true,w);if !k{return nil,false};doc,k=silver.ScopedSourcePrettyConcat(doc,value);if !k{return nil,false};return sourceSMTDocAppend(doc,">")
  case "Seq","Set","Multiset":
   doc,k:=sourceSMTDocText(owner.kind+"<");if !k{return nil,false};element,k:=sourceSMTDoRenderSort(x,owner.first,true,w);if !k{return nil,false};doc,k=silver.ScopedSourcePrettyConcat(doc,element);if !k{return nil,false};return sourceSMTDocAppend(doc,">")
  case "HeapSort":
   doc,k:=sourceSMTDocText("$Hp<");if !k{return nil,false};element,k:=sourceSMTDoRenderSort(x,owner.first,true,w);if !k{return nil,false};doc,k=silver.ScopedSourcePrettyConcat(doc,element);if !k{return nil,false};return sourceSMTDocAppend(doc,">")
  }
 }
 // Actual original stable singleton module access and comparison.
 for _,entry:=range []struct{kind,text string}{{"PredHeapSort","$Hp<$Pred>"},{"PredMaskSort","$Hp<$PredMask>"},{"WandHeapSort","$Hp<$MWSF>"}}{
  stable,k:=sourceSpecialSort(entry.kind,w.specialModules);if !k{return nil,false};same,k:=sourceSortEqual(stable,sort);if !k{return nil,false};if same{return sourceSMTDocText(entry.text)}
 }
 if owner,k:=sourceCompositeSortFields(sort);k{
  switch owner.kind{case "UserSort","SMTSort":
   if owner.kind=="SMTSort"&&!alwaysSanitize{return sourceSMTDocText(owner.id.Name())}
   text,k:=sourceSMTRenderIdentifier(x,owner.id,true);if !k{return nil,false};return sourceSMTDocText(text)
  }
 }
 same,k:=sourceSMTStableSortMatch(w,"Unit",sort);if !k{return nil,false};if same{return sourceSMTDocText("")}
 if owner,k:=sourceCompositeSortFields(sort);k{
  switch owner.kind{
  case "FieldValueFunction","PredicateSnapFunction":
   prefix:="$FVF<";if owner.kind=="PredicateSnapFunction"{prefix="$PSF<"};doc,k:=sourceSMTDocText(prefix);if !k{return nil,false};doc,k=sourceSMTDocAppend(doc,owner.field);if !k{return nil,false};return sourceSMTDocAppend(doc,">")
  case "FieldPermFunction":return sourceSMTDocText("$FPM")
  case "PredicatePermFunction":return sourceSMTDocText("$PPM")
  }
 }
 // Last original stable MagicWandSnapFunction.
 stable,k:=sourceSpecialSort("MagicWandSnapFunction",w.specialModules);if !k{return nil,false};same,k=sourceSortEqual(stable,sort);if !k{return nil,false};if same{return sourceSMTDocText("$MWSF")}
 return nil,false
}
func sourceSMTConvertSort(x *TermToSMTLib2Converter,sort Sort,sanitized bool)(string,bool){
 if !sourceSMTTermConverterKnown(x)||x.sourceSMT.sortRender==nil{return "",false}
 // Original super.pretty(defaultWidth, render/doRender). Width first.
 width:=x.sourceSMT.width;doc,k:=sourceSMTDoRenderSort(x,sort,sanitized,x.sourceSMT.sortRender);if !k{return "",false};return silver.ScopedSourcePrettyLayout(width,doc)
}
