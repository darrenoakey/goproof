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
// Scallop 4.0.4 Scallop.scala95–166 original goParseRest and parseRest.
// Selected success and exact lower trailing parser; exceptions held.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceScallopNewParsedBinding(option sourceScallopDescriptor,invocation string,args sourcewriterlist.List[string])(*sourceScallopParsedBinding,bool){
 if option==nil||!option.sourceCliDescriptorKnown(){return nil,false}
 inner,known:=newSourceScallopInvocation(invocation,args);if !known{return nil,false}
 return &sourceScallopParsedBinding{option:option,invocation:inner},true
}
func(b *sourceScallopBuilder)goParseRest(leading sourcewriterlist.List[string],lastMulti sourceoption.Option[*sourceScallopLastMultiArg],trailing sourcewriterlist.List[string])(sourcewriterlist.List[*sourceScallopParsedBinding],bool){
 var no sourcewriterlist.List[*sourceScallopParsedBinding]
 if !b.known()||!leading.Known()||!lastMulti.Known()||!trailing.Known(){return no,false}
 if lastMulti.IsDefined(){
  entry:=lastMulti.Get();if entry==nil||entry.option==nil||!entry.option.sourceCliDescriptorKnown(){return no,false}
  tag:=entry.option.argumentType()
  switch{
  case tag==sourceScallopFlagArgType():
   value,known:=sourceScallopNewParsedBinding(entry.option,entry.invocation,sourcewriterlist.Nil[string]());if !known{return no,false}
   rest,known:=b.goParseRest(leading,sourceoption.None[*sourceScallopLastMultiArg](),trailing);if !known{return no,false}
   return sourcewriterlist.Cons(value,rest),true
  case tag==sourceScallopSingleArgType():
   if trailing.Len()<=0{return no,false} // original WrongOptionFormat held
   value,known:=sourceScallopNewParsedBinding(entry.option,entry.invocation,sourcewriterlist.Take(trailing,1));if !known{return no,false}
   rest,known:=b.goParseRest(leading,sourceoption.None[*sourceScallopLastMultiArg](),sourcewriterlist.DropOne(trailing));if !known{return no,false}
   return sourcewriterlist.Cons(value,rest),true
  case tag==sourceScallopManyArgType():
   if trailing.IsEmpty(){
    value,known:=sourceScallopNewParsedBinding(entry.option,entry.invocation,sourcewriterlist.Nil[string]());if !known{return no,false}
    return sourcewriterlist.Literal(value),true
   }
  default:return no,false
  }
 }
 return b.parseRest(leading,lastMulti,trailing)
}
func(b *sourceScallopBuilder)parseRest(leading sourcewriterlist.List[string],lastMulti sourceoption.Option[*sourceScallopLastMultiArg],trailing sourcewriterlist.List[string])(sourcewriterlist.List[*sourceScallopParsedBinding],bool){
 var no sourcewriterlist.List[*sourceScallopParsedBinding]
 options,known:=sourcewriterlist.FilterQualified(b.f.opts,func(o sourceScallopDescriptor)(bool,bool){if o==nil||!o.sourceCliDescriptorKnown(){return false,false};return o.positional(),true})
 if !known{return no,false}
 pair:=&struct{last sourceoption.Option[*sourceScallopLastMultiArg];options sourcewriterlist.List[sourceScallopDescriptor]}{lastMulti,options}
 if pair.last.IsEmpty()&&!pair.options.IsEmpty()&&sourcewriterlist.DropOne(pair.options).IsEmpty(){
  single:=sourcewriterlist.Head(pair.options)
  if single.argumentType()==sourceScallopManyArgType(){
   value,known:=sourceScallopNewParsedBinding(single,"",sourcewriterlist.Concat(leading,trailing));if !known{return no,false}
   return sourcewriterlist.Literal(value),true
  }
 }
 if pair.last.IsDefined()&&pair.options.IsEmpty()&&leading.IsEmpty(){
  single:=pair.last.Get()
  if single.option.argumentType()==sourceScallopManyArgType(){
   value,known:=sourceScallopNewParsedBinding(single.option,single.invocation,trailing);if !known{return no,false}
   return sourcewriterlist.Literal(value),true
  }
 }
 initial,known:=sourceScallopTrailingParseInitial();if !known{return no,false}
 result,known:=sourceScallopTrailingParse(leading,lastMulti,trailing,options,initial)
 if !known||!result.known(){return no,false}
 if !result.excessArguments.IsEmpty(){return no,false} // ExcessArguments held
 bad,known:=sourcewriterlist.FindQualified(result.result,func(e *sourceScallopTrailingEntry)(bool,bool){
  if e==nil||!e.result.known(){return false,false};return !e.result.right,true
 })
 if !known||bad.IsDefined(){return no,false} // exact error formatter held
 return sourcewriterlist.FlatMapSeq(result.result,func(e *sourceScallopTrailingEntry)(sourcewriterlist.List[*sourceScallopParsedBinding],sourcewritervec.SourceWriterEffectVector[*sourceScallopParsedBinding],bool){
  var nov sourcewritervec.SourceWriterEffectVector[*sourceScallopParsedBinding]
  if e==nil||!e.result.known()||!e.result.right{return no,nov,false}
  args:=e.result.args
  if !args.IsEmpty()||e.option.requiredValue(){
   value,known:=sourceScallopNewParsedBinding(e.option,e.invocation,args);if !known{return no,nov,false}
   return sourcewriterlist.Literal(value),nov,true
  }
  return sourcewriterlist.Nil[*sourceScallopParsedBinding](),nov,true
 })
}
