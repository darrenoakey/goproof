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
// Scallop 4.0.4 original TrailingArgumentsParser.ParseResult product,
// lazy failedConverters, compare and isFailed, selected concrete Lists.
package scallop
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceScallopTrailingErrorBinding struct{message string;args sourcewriterlist.List[string]}
type sourceScallopTrailingArgs struct{
 right bool
 args sourcewriterlist.List[string]
 errorValue *sourceScallopTrailingErrorBinding
}
func sourceScallopTrailingRight(args sourcewriterlist.List[string]) *sourceScallopTrailingArgs{
 return &sourceScallopTrailingArgs{right:true,args:args}
}
func sourceScallopTrailingLeft(message string,args sourcewriterlist.List[string])*sourceScallopTrailingArgs{
 pair:=&sourceScallopTrailingErrorBinding{message:message,args:args}
 return &sourceScallopTrailingArgs{errorValue:pair}
}
func(a *sourceScallopTrailingArgs)known()bool{
 return a!=nil&&(a.right&&a.args.Known()&&a.errorValue==nil||!a.right&&!a.args.Known()&&a.errorValue!=nil&&a.errorValue.args.Known())
}
type sourceScallopTrailingEntry struct{
 option sourceScallopDescriptor
 invocation string
 result *sourceScallopTrailingArgs
}
type sourceScallopTrailingParseResult struct{
 result sourcewriterlist.List[*sourceScallopTrailingEntry]
 failedArgumentsCount int32
 excessArguments sourcewriterlist.List[string]
 failedConverters rt.Lazy[int32]
}
func sourceScallopNewTrailingParseResult(result sourcewriterlist.List[*sourceScallopTrailingEntry],failedArgumentsCount int32,excessArguments sourcewriterlist.List[string])(*sourceScallopTrailingParseResult,bool){
 if !result.Known()||!excessArguments.Known(){return nil,false}
 known:=true
 result.Each(func(e *sourceScallopTrailingEntry){if e==nil||e.option==nil||!e.option.sourceCliDescriptorKnown()||!e.result.known(){known=false}})
 if !known{return nil,false}
 return &sourceScallopTrailingParseResult{result:result,failedArgumentsCount:failedArgumentsCount,excessArguments:excessArguments},true
}
func sourceScallopTrailingParseInitial()(*sourceScallopTrailingParseResult,bool){
 return sourceScallopNewTrailingParseResult(sourcewriterlist.Nil[*sourceScallopTrailingEntry](),0,sourcewriterlist.Nil[string]())
}
func(r *sourceScallopTrailingParseResult)known()bool{return r!=nil&&r.result.Known()&&r.excessArguments.Known()}
func(r *sourceScallopTrailingParseResult)failedConverterCount()(int32,bool){
 if !r.known(){return 0,false}
 return r.failedConverters.GetQualified(func()(int32,bool){
  var count int32
  known:=true
  r.result.Each(func(e *sourceScallopTrailingEntry){
   if e==nil||!e.result.known(){known=false;return}
   if !e.result.right{count++}
  })
  return count,known
 },func(int32)bool{return true})
}
func(r *sourceScallopTrailingParseResult)compare(other *sourceScallopTrailingParseResult)(int,bool){
 if !r.known()||!other.known(){return 0,false}
 a,known:=r.failedConverterCount();if !known{return 0,false}
 b,known:=other.failedConverterCount();if !known{return 0,false}
 if a<b{return -1,true}
 a,known=r.failedConverterCount();if !known{return 0,false}
 b,known=other.failedConverterCount();if !known{return 0,false}
 if a>b{return 1,true}
 if r.failedArgumentsCount<other.failedArgumentsCount{return -1,true}
 if r.failedArgumentsCount>other.failedArgumentsCount{return 1,true}
 return 0,true
}
func(r *sourceScallopTrailingParseResult)isFailed()(bool,bool){
 if !r.known(){return false,false}
 if r.failedArgumentsCount>0||!r.excessArguments.IsEmpty(){return true,true}
 for xs:=r.result;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){
  entry:=sourcewriterlist.Head(xs)
  if entry==nil||!entry.result.known(){return false,false}
  if !entry.result.right{return true,true}
 }
 return false,true
}
