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
// Scallop 4.0.4 TrailingArgumentsParser.inner actual bounded
// backtracking on admitted concrete List and converter descriptors.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceScallopTrailingRecur func(*sourceScallopTrailingParseResult,sourcewriterlist.List[string],sourcewriterlist.List[string])(*sourceScallopTrailingParseResult,bool)
func sourceScallopTrailingInner(args sourcewriterlist.List[string],option sourceScallopDescriptor,invocation string,acc *sourceScallopTrailingParseResult,recur sourceScallopTrailingRecur)(*sourceScallopTrailingParseResult,bool){
 if !args.Known()||option==nil||!option.sourceCliDescriptorKnown()||!acc.known()||recur==nil{return nil,false}
 bestMatch:=sourceoption.None[*sourceScallopTrailingParseResult]()
 minLength:=int32(0)
 if option.argumentType()!=sourceScallopFlagArgType()&&option.requiredValue(){minLength=1}
 tag:=option.argumentType()
 var maxLength int32
 switch{
 case tag==sourceScallopFlagArgType():maxLength=0
 case tag==sourceScallopSingleArgType():maxLength=int32(args.Len());if maxLength>1{maxLength=1}
 case tag==sourceScallopManyArgType():maxLength=int32(args.Len())
 default:return nil,false
 }
 if minLength>maxLength{
  failed:=sourceScallopTrailingLeft("not enough arguments",args)
  entry:=&sourceScallopTrailingEntry{option:option,invocation:invocation,result:failed}
  result,known:=sourceScallopNewTrailingParseResult(sourcewriterlist.Cons(entry,acc.result),acc.failedArgumentsCount+int32(args.Len()),sourcewriterlist.Nil[string]())
  if !known{return nil,false}
  return recur(result,sourcewriterlist.Nil[string](),sourcewriterlist.Nil[string]())
 }
 matchLength:=maxLength
 for matchLength>=minLength{
  pair,known:=sourcewriterlist.SplitAt(args,int(matchLength));if !known{return nil,false}
  matchedArgs,restArgs:=pair.Prefix(),pair.Suffix()
  var current *sourceScallopTrailingParseResult
  if option.requiredValue()||matchLength>0{
   tuple,known:=newSourceScallopInvocation(invocation,matchedArgs);if !known{return nil,false}
   parsed,known:=option.parseErased(sourcewriterlist.Literal(tuple));if !known{return nil,false}
   if parsed.isRight(){
    entry:=&sourceScallopTrailingEntry{option:option,invocation:invocation,result:sourceScallopTrailingRight(matchedArgs)}
    current,known=sourceScallopNewTrailingParseResult(sourcewriterlist.Cons(entry,acc.result),acc.failedArgumentsCount,acc.excessArguments)
   }else{
    message,ok:=parsed.leftMessage();if !ok{return nil,false}
    entry:=&sourceScallopTrailingEntry{option:option,invocation:invocation,result:sourceScallopTrailingLeft(message,matchedArgs)}
    current,known=sourceScallopNewTrailingParseResult(sourcewriterlist.Cons(entry,acc.result),acc.failedArgumentsCount+int32(matchedArgs.Len()),acc.excessArguments)
   }
   if !known{return nil,false}
  }else{
   // Actual Right(Nil) temporary before Right pattern, no converter.
   emptyRight:=sourceScallopTrailingRight(sourcewriterlist.Nil[string]())
   if !emptyRight.right{return nil,false}
   entry:=&sourceScallopTrailingEntry{option:option,invocation:invocation,result:sourceScallopTrailingRight(matchedArgs)}
   current,known=sourceScallopNewTrailingParseResult(sourcewriterlist.Cons(entry,acc.result),acc.failedArgumentsCount,acc.excessArguments)
   if !known{return nil,false}
  }
  result,known:=recur(current,matchedArgs,restArgs);if !known||!result.known(){return nil,false}
  failed,known:=result.isFailed();if !known{return nil,false};if !failed{return result,true}
  if bestMatch.IsDefined(){
   old:=bestMatch.Get()
   order,known:=old.compare(result);if !known{return nil,false}
   if order<=0{bestMatch=sourceoption.Some(old)}else{bestMatch=sourceoption.Some(result)}
  }else{bestMatch=sourceoption.Some(result)}
  matchLength--
 }
 if !bestMatch.IsDefined(){return nil,false}
 return bestMatch.Get(),true
}
