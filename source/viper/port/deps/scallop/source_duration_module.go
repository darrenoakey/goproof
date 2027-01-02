// Copyright (C) 2012 Platon Pronko and Chris Hodapp
//
// Permission is hereby granted, free of charge, to any person obtaining a copy of
//  this software and associated documentation files (the "Software"), to deal in
//  the Software without restriction, including without limitation the rights to
//  use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies 
// of the Software, and to permit persons to whom the Software is furnished to do
//  so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all 
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR 
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, 
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE 
// UTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
// WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN 
// CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
// Scala 2.13.18 Duration.scala82–165 original eager labels maps and
// singleton suffix. Actual enum hash witness is REQUIRED and held;
// never substitutes ordinal/name hashing for Java identity hash.
package scallop
import("strings";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceScallopUnitLabel struct{unit *sourceScallopTimeUnit;label string}
type sourceScallopLabelUnit struct{label string;unit *sourceScallopTimeUnit}
type sourceScallopDurationModule struct{
 labels sourcewriterlist.List[*sourceScallopUnitLabel]
 timeUnitName scalachamp.Map[*sourceScallopTimeUnit,string]
 timeUnit scalachamp.Map[string,*sourceScallopTimeUnit]
 values *sourceScallopDurationValues
}
// Original words(s): trim then split("\s+").toList. Selected original
// fixed literals separated only by ASCII spaces, split array projection
// backing held, fresh strict List before any caller maps.
func sourceScallopDurationWords(s string)(sourcewriterlist.List[string],bool){
 if s==""||strings.HasPrefix(s," ")||strings.HasSuffix(s," ")||strings.Contains(s,"  "){return sourcewriterlist.List[string]{},false}
 fields:=strings.Split(s," ")
 return sourcewriterlist.Literal(fields...),true
}
func sourceScallopDurationExpand(labels string)(sourcewriterlist.List[string],bool){
 words,known:=sourceScallopDurationWords(labels);if !known||words.IsEmpty(){return sourcewriterlist.List[string]{},false}
 hd,rest:=sourcewriterlist.Head(words),sourcewriterlist.DropOne(words)
 suffix,known:=sourcewriterlist.FlatMapSeq(rest,func(s string)(sourcewriterlist.List[string],sourcewritervec.SourceWriterEffectVector[string],bool){
  return sourcewriterlist.Literal(s,s+"s"),sourcewritervec.SourceWriterEffectVector[string]{},true
 })
 if !known{return sourcewriterlist.List[string]{},false}
 return sourcewriterlist.Cons(hd,suffix),true
}
func newSourceScallopDurationModule(enumIdentityHash func(*sourceScallopTimeUnit)(uint32,bool))(*sourceScallopDurationModule,bool){
 if enumIdentityHash==nil{return nil,false}
 units:=sourceScallopTimeUnitsValue()
 labels:=sourcewriterlist.Literal(
  &sourceScallopUnitLabel{units.day,"d day"},&sourceScallopUnitLabel{units.hour,"h hr hour"},
  &sourceScallopUnitLabel{units.minute,"m min minute"},&sourceScallopUnitLabel{units.second,"s sec second"},
  &sourceScallopUnitLabel{units.milli,"ms milli millisecond"},&sourceScallopUnitLabel{units.micro,"µs micro microsecond"},
  &sourceScallopUnitLabel{units.nano,"ns nano nanosecond"})
 equal:=func(a,b *sourceScallopTimeUnit)(bool,bool){return a==b,a.known()&&b.known()}
 keys,known:=scalachamp.NewOps(enumIdentityHash,equal,equal);if !known{return nil,false}
 labelOps,known:=scalachamp.NewMapOps(keys,sourceScallopStringEqual);if !known{return nil,false}
 first,known:=scalachamp.NewMapBuilder(labelOps,scalachamp.SmallMapFactory);if !known{return nil,false}
 // Original List.toMap complete builder before view.mapValues.
 for xs:=labels;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){pair:=sourcewriterlist.Head(xs);if !first.Add(pair.unit,pair.label){return nil,false}}
 raw:=first.Result()
 // Independent view.mapValues(s => words(s).last).toMap: original
 // Map iterator order, callback only on next, fresh outgoing pair.
 names,known:=scalachamp.NewMapBuilder(labelOps,scalachamp.SmallMapFactory);if !known{return nil,false}
 if !raw.Each(func(e scalachamp.MapEntry[*sourceScallopTimeUnit,string])bool{
  input:=&sourceScallopUnitLabel{e.Key,e.Value}
  words,known:=sourceScallopDurationWords(input.label);if !known{return false}
  last,known:=sourcewriterlist.LastNonEmpty(words);if !known{return false}
  output:=&sourceScallopUnitLabel{input.unit,last}
  return names.Add(output.unit,output.label)
 }){return nil,false}
 standard:=names.Result()
 // Original strict List.flatMap complete expand+map for every label,
 // then separate toMap builder; no fused insertion before next expansion.
 aliases,known:=sourcewriterlist.FlatMapSeq(labels,func(binding *sourceScallopUnitLabel)(sourcewriterlist.List[*sourceScallopLabelUnit],sourcewritervec.SourceWriterEffectVector[*sourceScallopLabelUnit],bool){
  var nov sourcewritervec.SourceWriterEffectVector[*sourceScallopLabelUnit]
  expanded,known:=sourceScallopDurationExpand(binding.label);if !known{return sourcewriterlist.List[*sourceScallopLabelUnit]{},nov,false}
  mapped:=sourcewriterlist.Map(expanded,func(label string)*sourceScallopLabelUnit{return &sourceScallopLabelUnit{label,binding.unit}})
  return mapped,nov,true
 })
 if !known{return nil,false}
 stringKeys,known:=sourceScallopStringOps();if !known{return nil,false}
 aliasOps,known:=scalachamp.NewMapOps(stringKeys,equal);if !known{return nil,false}
 aliasBuilder,known:=scalachamp.NewMapBuilder(aliasOps,scalachamp.SmallMapFactory);if !known{return nil,false}
 for xs:=aliases;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){pair:=sourcewriterlist.Head(xs);if !aliasBuilder.Add(pair.label,pair.unit){return nil,false}}
 timeUnit:=aliasBuilder.Result()
 values,known:=newSourceScallopDurationValues();if !known{return nil,false}
 return &sourceScallopDurationModule{labels:labels,timeUnitName:standard,timeUnit:timeUnit,values:values},true
}
