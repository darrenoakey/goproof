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
// Scallop 4.0.4 TrailingArgumentsParser.scala120–215 actual recursive
// partition callbacks, selected concrete Lists/Option and converter owners.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceScallopLastMultiArg struct{option sourceScallopDescriptor;invocation string}
func sourceScallopTrailingParse(leadingArgs sourcewriterlist.List[string],lastMultiArg sourceoption.Option[*sourceScallopLastMultiArg],trailingArgs sourcewriterlist.List[string],trailingOptions sourcewriterlist.List[sourceScallopDescriptor],acc *sourceScallopTrailingParseResult)(*sourceScallopTrailingParseResult,bool){
 if !leadingArgs.Known()||!lastMultiArg.Known()||!trailingArgs.Known()||!trailingOptions.Known()||!acc.known(){return nil,false}
 if lastMultiArg.IsDefined(){
  m:=lastMultiArg.Get();if m==nil||m.option==nil||!m.option.sourceCliDescriptorKnown(){return nil,false}
 }
 if !leadingArgs.IsEmpty(){
  if trailingOptions.IsEmpty(){
   result:=sourcewriterlist.Reverse(acc.result)
   failed:=acc.failedArgumentsCount+int32(leadingArgs.Len())+int32(trailingArgs.Len())
   return sourceScallopNewTrailingParseResult(result,failed,leadingArgs)
  }
  trailingOption:=sourcewriterlist.Head(trailingOptions)
  restOptions:=sourcewriterlist.DropOne(trailingOptions)
  if lastMultiArg.IsEmpty(){
   noLeading:=sourcewriterlist.Nil[string]()
   noMulti:=sourceoption.None[*sourceScallopLastMultiArg]()
   joined:=sourcewriterlist.Concat(leadingArgs,trailingArgs)
   return sourceScallopTrailingParse(noLeading,noMulti,joined,trailingOptions,acc)
  }
  multi:=lastMultiArg.Get()
  return sourceScallopTrailingInner(leadingArgs,trailingOption,"",acc,func(trailingResult *sourceScallopTrailingParseResult,trailingMatched,trailingRest sourcewriterlist.List[string])(*sourceScallopTrailingParseResult,bool){
   if !trailingRest.IsEmpty(){
    return sourceScallopTrailingParse(trailingRest,lastMultiArg,trailingArgs,restOptions,trailingResult)
   }
   return sourceScallopTrailingInner(trailingArgs,multi.option,multi.invocation,trailingResult,func(multiResult *sourceScallopTrailingParseResult,multiMatched,multiRest sourcewriterlist.List[string])(*sourceScallopTrailingParseResult,bool){
    // Actual two cons extractor, retaining first tuple and remaining tail.
    if multiResult.result.IsEmpty(){return nil,false}
    multiEntry:=sourcewriterlist.Head(multiResult.result)
    afterMulti:=sourcewriterlist.DropOne(multiResult.result)
    if afterMulti.IsEmpty(){return nil,false}
    previousTrailing:=sourcewriterlist.Head(afterMulti)
    if previousTrailing==nil{return nil,false}
    restResult:=sourcewriterlist.DropOne(afterMulti)
    noLeading:=sourcewriterlist.Nil[string]()
    noMulti:=sourceoption.None[*sourceScallopLastMultiArg]()
    joined:=sourcewriterlist.Concat(trailingMatched,multiRest)
    opts:=sourcewriterlist.Cons(trailingOption,restOptions)
    copied,known:=sourceScallopNewTrailingParseResult(sourcewriterlist.Cons(multiEntry,restResult),multiResult.failedArgumentsCount,multiResult.excessArguments);if !known{return nil,false}
    return sourceScallopTrailingParse(noLeading,noMulti,joined,opts,copied)
   })
  })
 }
 // Original fresh (lastMultiArgOption,trailingOptions) match product.
 pair:=&struct{multi sourceoption.Option[*sourceScallopLastMultiArg];options sourcewriterlist.List[sourceScallopDescriptor]}{lastMultiArg,trailingOptions}
 if pair.multi.IsEmpty()&&pair.options.IsEmpty(){
  if trailingArgs.IsEmpty(){return sourceScallopNewTrailingParseResult(sourcewriterlist.Reverse(acc.result),acc.failedArgumentsCount,acc.excessArguments)}
  return sourceScallopNewTrailingParseResult(sourcewriterlist.Reverse(acc.result),acc.failedArgumentsCount+int32(trailingArgs.Len()),trailingArgs)
 }
 if pair.multi.IsDefined(){
  multi:=pair.multi.Get()
  return sourceScallopTrailingInner(trailingArgs,multi.option,multi.invocation,acc,func(result *sourceScallopTrailingParseResult,matched,rest sourcewriterlist.List[string])(*sourceScallopTrailingParseResult,bool){
   return sourceScallopTrailingParse(sourcewriterlist.Nil[string](),sourceoption.None[*sourceScallopLastMultiArg](),rest,trailingOptions,result)
  })
 }
 trailingOption:=sourcewriterlist.Head(pair.options)
 restOptions:=sourcewriterlist.DropOne(pair.options)
 return sourceScallopTrailingInner(trailingArgs,trailingOption,"",acc,func(result *sourceScallopTrailingParseResult,matched,rest sourcewriterlist.List[string])(*sourceScallopTrailingParseResult,bool){
  return sourceScallopTrailingParse(sourcewriterlist.Nil[string](),sourceoption.None[*sourceScallopLastMultiArg](),rest,restOptions,result)
 })
}
