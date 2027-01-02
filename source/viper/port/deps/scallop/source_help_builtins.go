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
// Scallop 4.0.4 Scallop.scala17–42/464–482: original fresh builtins
// and selected root getHelpOption and getVersionOption lazy paths.
// All supplied descriptors must prove empty actual short aliases for
// fallback collision search. Formatter and broader short lookup held.
package scallop
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceScallopBuiltin(name,descr string,flag *sourceScallopConverter[bool])(*sourceScallopSimpleOption[bool],bool){
 if !flag.known()||flag.argType!=sourceScallopFlagArgType(){return nil,false}
 return newSourceScallopSimpleOption(name,sourceoption.None[uint16](),descr,false,flag,func()(sourceoption.Option[bool],bool){return sourceoption.None[bool](),true},func(bool)(bool,bool){return true,true},"",false,true)
}
func sourceScallopBuiltinHelpFlag(flag *sourceScallopConverter[bool])(*sourceScallopSimpleOption[bool],bool){return sourceScallopBuiltin("help","Show help message",flag)}
func sourceScallopBuiltinVersionFlag(flag *sourceScallopConverter[bool])(*sourceScallopSimpleOption[bool],bool){return sourceScallopBuiltin("version","Show version of this program",flag)}
func sourceScallopBuiltinCopyShort(o *sourceScallopSimpleOption[bool],short uint16)(*sourceScallopSimpleOption[bool],bool){
 if !o.sourceCliDescriptorKnown(){return nil,false}
 return newSourceScallopSimpleOption(o.name,sourceoption.Some(short),o.descr,o.required,o.converter,o.defaultValue,o.validator,o.argName,o.hidden,false)
}
func sourceScallopEmptyShortNames(o sourceScallopDescriptor)(sourcewriterlist.List[uint16],bool){
 if o==nil||!o.sourceCliDescriptorKnown(){return sourcewriterlist.List[uint16]{},false}
 shorts,known:=o.shortNames();if !known{return sourcewriterlist.List[uint16]{},false}
 required:=o.requiredShortNames()
 joined:=sourcewriterlist.Concat(shorts,required)
 ops,known:=sourceScallopCharOps();if !known{return sourcewriterlist.List[uint16]{},false}
 set,known:=scalachamp.NewSourceDistinctSet(ops);if !known{return sourcewriterlist.List[uint16]{},false}
 distinct,known:=sourcewriterlist.DistinctQualified(joined,set.Add);if !known||!distinct.IsEmpty(){return sourcewriterlist.List[uint16]{},false}
 return sourcewriterlist.FilterQualified(distinct,func(uint16)(bool,bool){return false,false})
}
func(b *sourceScallopBuilder)noShortCollisionSelected(short uint16)(bool,bool){
 if !b.known(){return false,false}
 for xs:=b.f.opts;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){
  actual,known:=sourceScallopEmptyShortNames(sourcewriterlist.Head(xs));if !known{return false,false}
  // Actual getOptionShortNames(opt).contains(short) on empty List.
  if !actual.IsEmpty(){return false,false}
 }
 return true,true
}
func(b *sourceScallopBuilder)helpOptionSelected(flagGetter func()(*sourceScallopConverter[bool],bool))(sourceScallopDescriptor,bool){
 if !b.known()||flagGetter==nil{return nil,false}
 return b.getHelpOption.GetQualified(func()(sourceScallopDescriptor,bool){
  found,known:=b.optionNamed("help");if !known{return nil,false}
  if found.IsDefined(){return found.Get(),true}
  clear,known:=b.noShortCollisionSelected('h');if !known||!clear{return nil,false}
  flag,known:=flagGetter();if !known{return nil,false}
  original,known:=sourceScallopBuiltinHelpFlag(flag);if !known{return nil,false}
  return sourceScallopBuiltinCopyShort(original,'h')
 },func(o sourceScallopDescriptor)bool{return o!=nil&&o.sourceCliDescriptorKnown()})
}
func(b *sourceScallopBuilder)versionOptionSelected(flagGetter func()(*sourceScallopConverter[bool],bool))(sourceoption.Option[sourceScallopDescriptor],bool){
 var no sourceoption.Option[sourceScallopDescriptor]
 if !b.known()||flagGetter==nil{return no,false}
 return b.getVersionOption.GetQualified(func()(sourceoption.Option[sourceScallopDescriptor],bool){
  if b.f.vers.IsEmpty(){return sourceoption.None[sourceScallopDescriptor](),true}
  found,known:=b.optionNamed("version");if !known{return no,false}
  if found.IsDefined(){return sourceoption.Some(found.Get()),true}
  clear,known:=b.noShortCollisionSelected('v');if !known||!clear{return no,false}
  flag,known:=flagGetter();if !known{return no,false}
  original,known:=sourceScallopBuiltinVersionFlag(flag);if !known{return no,false}
  copied,known:=sourceScallopBuiltinCopyShort(original,'v');if !known{return no,false}
  return sourceoption.Some[sourceScallopDescriptor](copied),true
 },func(o sourceoption.Option[sourceScallopDescriptor])bool{return o.Known()&&(!o.IsDefined()||o.Get()!=nil&&o.Get().sourceCliDescriptorKnown())})
}
