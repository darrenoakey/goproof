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
// Scallop 4.0.4 Scallop.scala168–282 selected original parse tail:
// actual long options, separator and non-option leading arguments.
package scallop
import("strings";"unicode/utf16";"unicode/utf8";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceScallopIsOptionName(s string)(bool,bool){
 if !utf8.ValidString(s){return false,false}
 if !strings.HasPrefix(s,"-"){return false,true}
 units:=utf16.Encode([]rune(s))
 if len(units)>1{u:=units[1];if u>127{if u>=0xd800&&u<=0xdfff{return true,true};return false,false};return !(u>='0'&&u<='9'),true}
 if len(units)==1{return false,true}
 return true,true
}
func sourceScallopListStringExists(v sourcewriterlist.List[string],f func(string)bool)bool{
 for ;!v.IsEmpty();v=sourcewriterlist.DropOne(v){if f(sourcewriterlist.Head(v)){return true}}
 return false
}
func sourceScallopRemoveFirstSeparator(args sourcewriterlist.List[string])(sourcewriterlist.List[string],bool){
 pair,known:=sourcewriterlist.SpanQualified(args,func(a string)(bool,bool){return a!="--",true});if !known{return sourcewriterlist.List[string]{},false}
 return sourcewriterlist.Concat(pair.Prefix(),sourcewriterlist.DropOne(pair.Suffix())),true
}
type sourceScallopMatchedArguments struct{matched,remaining sourcewriterlist.List[string]}
func(p *sourceScallopMatchedArguments)Prefix()sourcewriterlist.List[string]{return p.matched}
func(p *sourceScallopMatchedArguments)Suffix()sourcewriterlist.List[string]{return p.remaining}
type sourceScallopArgumentPair interface{Prefix()sourcewriterlist.List[string];Suffix()sourcewriterlist.List[string]}
func sourceScallopOptionMatchedArguments(option sourceScallopDescriptor,args sourcewriterlist.List[string])(sourceScallopArgumentPair,bool){
 if option==nil||!option.sourceCliDescriptorKnown()||!args.Known()||args.IsEmpty(){return nil,false}
 tag:=option.argumentType()
 switch{
 case tag==sourceScallopFlagArgType():return &sourceScallopMatchedArguments{sourcewriterlist.Nil[string](),sourcewriterlist.DropOne(args)},true
 case tag==sourceScallopSingleArgType():return &sourceScallopMatchedArguments{sourcewriterlist.Take(sourcewriterlist.DropOne(args),1),sourcewriterlist.DropOne(sourcewriterlist.DropOne(args))},true
 case tag==sourceScallopManyArgType():
  pair,known:=sourcewriterlist.SpanQualified(sourcewriterlist.DropOne(args),func(x string)(bool,bool){isOption,known:=sourceScallopIsOptionName(x);return !isOption,known});if !known{return nil,false}
  // Original span pair remains the one result; selected fields carried.
  return pair,true
 }
 return nil,false
}
func sourceScallopParseTailSelected(b *sourceScallopBuilder,acc sourcewriterlist.List[*sourceScallopParsedBinding],args,leading sourcewriterlist.List[string])(sourcewriterlist.List[*sourceScallopParsedBinding],bool){
 var no sourcewriterlist.List[*sourceScallopParsedBinding]
 if !b.known()||!acc.Known()||!args.Known()||!leading.Known(){return no,false}
 for {
  if args.IsEmpty(){
   if leading.IsEmpty(){return sourcewriterlist.Reverse(acc),true}
   prefix:=sourcewriterlist.Reverse(acc)
   leadingForward:=sourcewriterlist.Reverse(leading)
   remaining,known:=sourceScallopRemoveFirstSeparator(args);if !known{return no,false}
   suffix,known:=b.goParseRest(sourcewriterlist.Nil[string](),sourceoption.None[*sourceScallopLastMultiArg](),sourcewriterlist.Concat(leadingForward,remaining));if !known{return no,false}
   return sourcewriterlist.Concat(prefix,suffix),true
  }
  head:=sourcewriterlist.Head(args);if !utf8.ValidString(head){return no,false}
  if head=="--"{
   prefix:=sourcewriterlist.Reverse(acc)
   suffix,known:=b.goParseRest(sourcewriterlist.Reverse(leading),sourceoption.None[*sourceScallopLastMultiArg](),sourcewriterlist.DropOne(args));if !known{return no,false}
   return sourcewriterlist.Concat(prefix,suffix),true
  }
  isOption,known:=sourceScallopIsOptionName(sourcewriterlist.Head(args));if !known{return no,false}
  if isOption{
   if !strings.HasPrefix(sourcewriterlist.Head(args),"--"){return no,false} // short-name path held
   eq,known:=sourcewriterlist.FindQualified(b.f.opts,func(o sourceScallopDescriptor)(bool,bool){
    if o==nil||!o.sourceCliDescriptorKnown(){return false,false}
    return sourceScallopListStringExists(o.longNames(),func(name string)bool{return strings.HasPrefix(sourcewriterlist.Head(args),"--"+name+"=")}),true
   })
   if !known{return no,false}
   if eq.IsDefined(){
    // Original String.span with ASCII delimiter, selected valid UTF16.
    // Both substring values precede tuple and recursion.
    raw:=sourcewriterlist.Head(args)[2:]
    i:=strings.IndexByte(raw,'=');if i<0{return no,false}
    pair:=&struct{invocation,arg string}{raw[:i],raw[i:]}
    value,known:=sourceScallopNewParsedBinding(eq.Get(),pair.invocation,sourcewriterlist.Literal(pair.arg[1:]));if !known{return no,false}
    acc=sourcewriterlist.Cons(value,acc)
    args=sourcewriterlist.DropOne(args)
    continue
   }
   optionName:=sourcewriterlist.Head(args)[2:]
   option,known:=sourcewriterlist.FindQualified(b.f.opts,func(o sourceScallopDescriptor)(bool,bool){
    if o==nil||!o.sourceCliDescriptorKnown(){return false,false}
    return sourceScallopListStringExists(o.longNames(),func(n string)bool{return n==optionName}),true
   });if !known{return no,false}
   if option.IsEmpty(){return no,false} // builtin help/version and other errors held
   chosen:=option.Get()
   pair,known:=sourceScallopOptionMatchedArguments(chosen,args);if !known{return no,false}
   if pair.Suffix().IsEmpty(){
    prefix:=sourcewriterlist.Reverse(acc)
    forward:=sourcewriterlist.Reverse(leading)
    last:=sourceoption.Some(&sourceScallopLastMultiArg{option:chosen,invocation:sourcewriterlist.Head(args)[2:]})
    suffix,known:=b.goParseRest(forward,last,sourcewriterlist.DropOne(args));if !known{return no,false}
    return sourcewriterlist.Concat(prefix,suffix),true
   }
   value,known:=sourceScallopNewParsedBinding(chosen,sourcewriterlist.Head(args)[2:],pair.Prefix());if !known{return no,false}
   acc=sourcewriterlist.Cons(value,acc);args=pair.Suffix();continue
  }
  // Original number-only regex matches ASCII digits. Non-ASCII BMP
  // Character.isDigit table/version is technical in this lane.
  n:=sourcewriterlist.Head(args)
  number:=len(n)>1&&n[0]=='-'
  if number{for i:=1;i<len(n);i++{if n[i]<'0'||n[i]>'9'{number=false;break}}}
  if number{
   var count int32
   acc.Each(func(e *sourceScallopParsedBinding){ // admitted descriptors cannot be NumberArgOption
    if e==nil||e.option==nil||!e.option.sourceCliDescriptorKnown(){panic("unqualified Scallop number descriptor")}
   })
   opts,known:=sourcewriterlist.FilterQualified(b.f.opts,func(o sourceScallopDescriptor)(bool,bool){return false,o!=nil&&o.sourceCliDescriptorKnown()})
   if !known||count!=0{return no,false}
   found:=sourcewriterlist.HeadOption(opts) // drop(0) retains actual List
   if found.IsDefined(){return no,false}
  }
  // Original None or ordinary leading argument, tail first in call order.
  tail:=sourcewriterlist.DropOne(args)
  leading=sourcewriterlist.Cons(sourcewriterlist.Head(args),leading)
  args=tail
 }
}
