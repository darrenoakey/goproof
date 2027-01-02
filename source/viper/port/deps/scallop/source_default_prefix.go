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
// Scallop 4.0.4 DefaultConverters.scala13–47 trait initial prefix.
// Actual PartialFunction.empty singleton uses Scala 2.13.18 source
// license: Copyright EPFL and Lightbend, Inc. dba Akka; Apache 2.0.
package scallop
import("unicode/utf16";"unicode/utf8";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
// PartialFunction.empty is same erased object for all type arguments;
// adapter callback captures it; MatchError application is held.
type sourceScallopEmptyPartialFunction struct{
 self *sourceScallopEmptyPartialFunction
 lift func(any)sourceoption.Option[any]
}
var sourceScallopEmptyPartialFunctionCell rt.Lazy[*sourceScallopEmptyPartialFunction]
func sourceScallopEmptyPF()*sourceScallopEmptyPartialFunction{
 return sourceScallopEmptyPartialFunctionCell.Get(func()*sourceScallopEmptyPartialFunction{
  p:=&sourceScallopEmptyPartialFunction{};p.self=p
  p.lift=func(any)sourceoption.Option[any]{return sourceoption.None[any]()}
  return p
 })
}
func sourceScallopEmptyHandler[A any]()sourceScallopConversionHandler[A]{
 p:=sourceScallopEmptyPF()
 return func(any)(*sourceScallopParseResult[A],bool){
  if p==nil||p.self!=p{return nil,false}
  return nil,false // original empty domain; MatchError held
 }
}
func sourceScallopCharConversion(s string)(uint16,bool){
 if !utf8.ValidString(s){return 0,false}
 chars:=utf16.Encode([]rune(s))
 if len(chars)==0{return 0,false} // String.head failure and Try recovery held
 return chars[0],true
}
func sourceScallopIdentityString(s string)(string,bool){return s,utf8.ValidString(s)}
type sourceScallopDefaultPrefix struct{
 flagConverter *sourceScallopConverter[bool]
 charConverter *sourceScallopConverter[uint16]
 stringConverter *sourceScallopConverter[string]
}
// Original trait's first three eager val initializers only. This is
// not a published package-module owner: remaining trait vals and
// package object initializers must complete before actual access.
func newSourceScallopDefaultPrefix()(*sourceScallopDefaultPrefix,bool){
 p:=&sourceScallopDefaultPrefix{}
 flag,known:=newSourceScallopFlagConverter();if !known{return nil,false};p.flagConverter=flag
 char,known:=sourceScallopSingleArgConverter(sourceScallopCharConversion,sourceScallopEmptyHandler[uint16]());if !known{return nil,false};p.charConverter=char
 str,known:=sourceScallopSingleArgConverter(sourceScallopIdentityString,sourceScallopEmptyHandler[string]());if !known{return nil,false};p.stringConverter=str
 return p,true
}
