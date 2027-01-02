// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original TermToSMTLib2Converter constructor and sanitizer cache.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
type sourceSMTTermConverterOwner struct{
 self *TermToSMTLib2Converter;parentIndent,parentWidth int32;indent,width int32
 sanitizer *SmtlibNameSanitizer;cache *scalachamp.SourceMutableLookupMap[string,string];sortRender *sourceSMTSortRenderEffects;declRender *sourceSMTDeclRenderEffects;termRender *sourceSMTSelectedTermRenderEffects
}
func sourceNewSMTTermConverter(w *sourceSanitizerEffects)(*TermToSMTLib2Converter,bool){
 if !w.known(){return nil,false}
 // Original FastPrettyPrinterBase defaults then concrete overrides,
 // uninitialized Lazy untouched, sanitizedNamesCache initially null,
 // then eagerly actual SmtlibNameSanitizer.
 x:=&TermToSMTLib2Converter{defaultIndent:2,defaultWidth:80};x.InitSelf(x)
 sanitizer,k:=sourceNewSmtlibNameSanitizer(w);if !k{return nil,false};x.nameSanitizer=sanitizer
 x.sourceSMT=&sourceSMTTermConverterOwner{self:x,parentIndent:4,parentWidth:75,indent:2,width:80,sanitizer:sanitizer};return x,true
}
func sourceSMTTermConverterKnown(x *TermToSMTLib2Converter)bool{
 if x==nil||x.sourceSMT==nil||x.Self()!=x{return false};o:=x.sourceSMT
 return o.self==x&&o.parentIndent==4&&o.parentWidth==75&&o.indent==2&&o.width==80&&x.defaultIndent==int(o.indent)&&x.defaultWidth==int(o.width)&&x.nameSanitizer==o.sanitizer&&sourceSanitizerKnown(o.sanitizer)&&x.sanitizedNamesCache==nil
}
func(x *TermToSMTLib2Converter)requireSourceSMT(){if !sourceSMTTermConverterKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source TermToSMTLib2Converter owner unavailable"})}}
func(x *TermToSMTLib2Converter)requireOrdinarySMT(){if x.sourceSMT!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source TermToSMTLib2Converter native Cont/term held"})}}
func sourceSMTConverterStart(x *TermToSMTLib2Converter)bool{
 if !sourceSMTTermConverterKnown(x){return false}
 keys,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,silver.SourceCauseStringEqual,func(a,b string)(bool,bool){return false,a!=b});if !k{return false}
 cache,k:=scalachamp.NewSourceMutableLookupMap[string,string](keys);if !k{return false};x.sourceSMT.cache=cache;return true
}
func sourceSMTConverterReset(x *TermToSMTLib2Converter)bool{if !sourceSMTTermConverterKnown(x)||x.sourceSMT.cache==nil{return false};x.sourceSMT.cache.Clear();return true}
func sourceSMTConverterStop(x *TermToSMTLib2Converter)bool{if !sourceSMTTermConverterKnown(x){return false};if x.sourceSMT.cache!=nil{x.sourceSMT.cache.Clear()};return true}
func sourceSMTConverterSanitize(x *TermToSMTLib2Converter,text string)(string,bool){
 if !sourceSMTTermConverterKnown(x)||x.sourceSMT.cache==nil{return "",false}
 // Original actual mutable.Map.getOrElseUpdate source lookup then by-name
 // actual sanitizer only on miss, same cached String value returned.
 return x.sourceSMT.cache.GetOrElseUpdate(text,func()(string,bool){return sourceSanitizeName(x.sourceSMT.sanitizer,text)})
}
