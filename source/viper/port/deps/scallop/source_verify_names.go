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
// Scallop 4.0.4 Scallop.scala488–497 three independent duplicate
// name checks with actual List groupBy and immutable HashMap.filter.
package scallop
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceScallopNamesUnique[A any](names sourcewriterlist.List[A],ops *scalachamp.Ops[A])bool{
 grouped,known:=sourcewriterlist.GroupBy(names,ops,func(a A)(A,bool){return a,true});if !known{return false}
 duplicates,known:=grouped.Filter(func(e scalachamp.MapEntry[A,sourcewriterlist.List[A]])(bool,bool){
  if !e.Value.Known(){return false,false};return e.Value.Len()>1,true
 },false)
 if !known{return false}
 // Original foreach throws on first duplicate; formatter held.
 return duplicates.Each(func(scalachamp.MapEntry[A,sourcewriterlist.List[A]])bool{return false})
}
func sourceScallopStringOps()(*scalachamp.Ops[string],bool){
 return scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,sourceScallopStringEqual,sourceScallopStringEqual)
}
func sourceScallopCharOps()(*scalachamp.Ops[uint16],bool){
 equal:=func(a,b uint16)(bool,bool){return a==b,true}
 return scalachamp.NewOps(func(x uint16)(uint32,bool){return uint32(x),true},equal,equal)
}
func(b *sourceScallopBuilder)verifyNamesSelected()bool{
 if !b.known(){return false}
 names,known:=sourcewriterlist.MapQualified(b.f.opts,func(o sourceScallopDescriptor)(string,bool){if o==nil||!o.sourceCliDescriptorKnown(){return "",false};return o.nameValue(),true})
 if !known{return false}
 ops,known:=sourceScallopStringOps();if !known||!sourceScallopNamesUnique(names,ops){return false}
 longs,known:=sourcewriterlist.FlatMapSeq(b.f.opts,func(o sourceScallopDescriptor)(sourcewriterlist.List[string],sourcewritervec.SourceWriterEffectVector[string],bool){
  var nov sourcewritervec.SourceWriterEffectVector[string]
  if o==nil||!o.sourceCliDescriptorKnown(){return sourcewriterlist.List[string]{},nov,false}
  return o.longNames(),nov,true
 })
 if !known{return false}
 // Separate groupBy and new selected original hash/equality type law.
 ops,known=sourceScallopStringOps();if !known||!sourceScallopNamesUnique(longs,ops){return false}
 shorts,known:=sourcewriterlist.FlatMapSeq(b.f.opts,func(o sourceScallopDescriptor)(sourcewriterlist.List[uint16],sourcewritervec.SourceWriterEffectVector[uint16],bool){
  var nov sourcewritervec.SourceWriterEffectVector[uint16]
  if o==nil||!o.sourceCliDescriptorKnown(){return sourcewriterlist.List[uint16]{},nov,false}
  names:=o.requiredShortNames()
  if !names.Known(){return sourcewriterlist.List[uint16]{},nov,false}
  // StrictOptimizedSeqOps.distinctBy allocates a result builder and
  // mutable HashSet even for a singleton (unlike separate sizeCompare).
  ops,known:=sourceScallopCharOps();if !known{return sourcewriterlist.List[uint16]{},nov,false}
  seen,known:=scalachamp.NewSourceDistinctSet(ops);if !known{return sourcewriterlist.List[uint16]{},nov,false}
  unique,known:=sourcewriterlist.DistinctQualified(names,seen.Add)
  return unique,nov,known
 })
 if !known{return false}
 charOps,known:=sourceScallopCharOps();if !known{return false}
 return sourceScallopNamesUnique(shorts,charOps)
}
