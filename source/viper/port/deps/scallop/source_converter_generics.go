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
// Scallop 4.0.4 DefaultConverters.scala actual successful selected
// singleArgConverter and listArgConverter callback chronology.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceScallopConversion[A any]func(string)(A,bool)
// The handler is captured as original by-value argument even though
// no Exception recovery is admitted here. Technical failed callbacks
// refuse the lane rather than fabricating an exception/result.
type sourceScallopConversionHandler[A any]func(any)(*sourceScallopParseResult[A],bool)
func sourceScallopSingleArgConverter[A any](conv sourceScallopConversion[A],handler sourceScallopConversionHandler[A])(*sourceScallopConverter[A],bool){
 if conv==nil||handler==nil{return nil,false}
 return newSourceScallopConverter(sourceScallopSingleArgType,func(s sourceScallopCallList)(*sourceScallopParseResult[A],bool){
  if !s.Known(){return nil,false}
  if s.IsEmpty(){return sourceScallopRight(sourceoption.None[A]()),true}
  first:=sourcewriterlist.Head(s);if !first.known(){return nil,false}
  if !first.args.IsEmpty(){
   value:=sourcewriterlist.Head(first.args)
   if sourcewriterlist.DropOne(first.args).IsEmpty()&&sourcewriterlist.DropOne(s).IsEmpty(){
    converted,known:=conv(value)
    if !known{return nil,false} // Try failure/handler held
    right:=sourceScallopRight(sourceoption.Some(converted))
    success:=&sourceScallopTrySuccess[A]{value:right}
    // Success.recover(handler).recover(default) retains original Success.
    _=handler
    return success.value,true
   }
  }
  return sourceScallopLeft[A]("you should provide exactly one argument for this option"),true
 })
}
func sourceScallopListArgConverter[A any](conv sourceScallopConversion[A])(*sourceScallopConverter[sourcewriterlist.List[A]],bool){
 if conv==nil{return nil,false}
 return newSourceScallopConverter(sourceScallopManyArgType,func(s sourceScallopCallList)(*sourceScallopParseResult[sourcewriterlist.List[A]],bool){
  if !s.Known(){return nil,false}
  nested,known:=sourcewriterlist.MapQualified(s,func(e *sourceScallopInvocation)(sourcewriterlist.List[string],bool){if !e.known(){return sourcewriterlist.List[string]{},false};return e.args,true})
  if !known{return nil,false}
  flat,known:=sourcewriterlist.FlatMapSeq(nested,func(args sourcewriterlist.List[string])(sourcewriterlist.List[string],sourcewritervec.SourceWriterEffectVector[string],bool){return args,sourcewritervec.SourceWriterEffectVector[string]{},args.Known()})
  if !known{return nil,false}
  mapped,known:=sourcewriterlist.MapQualified(flat,func(x string)(A,bool){return conv(x)})
  if !known{return nil,false}
  if mapped.IsEmpty(){return sourceScallopRight(sourceoption.None[sourcewriterlist.List[A]]()),true}
  return sourceScallopRight(sourceoption.Some(mapped)),true
 })
}
