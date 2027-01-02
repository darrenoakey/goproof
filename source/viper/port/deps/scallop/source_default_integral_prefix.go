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
// Scallop 4.0.4 DefaultConverters.scala51–63, selected second
// initialization prefix for Byte, Short, Int, Long converters.
package scallop
// Source exception classifier type only. Actual JDK formatter,
// exception construction/Scala Try recover are separately held.
type sourceScallopNumberFormatException struct{message string}
func sourceScallopNumberHandler[A any](name string)sourceScallopConversionHandler[A]{
 return func(errorValue any)(*sourceScallopParseResult[A],bool){
  if n,ok:=errorValue.(*sourceScallopNumberFormatException);ok&&n!=nil{
   return sourceScallopLeft[A]("bad "+name+" value"),true
  }
  return nil,false // not defined; general PartialFunction apply held
 }
}
type sourceScallopIntegralPrefix struct{
 prefix *sourceScallopDefaultPrefix
 byteConverter *sourceScallopConverter[int8]
 shortConverter *sourceScallopConverter[int16]
 intConverter *sourceScallopConverter[int32]
 longConverter *sourceScallopConverter[int64]
}
func newSourceScallopIntegralPrefix(prefix *sourceScallopDefaultPrefix)(*sourceScallopIntegralPrefix,bool){
 if prefix==nil||!prefix.flagConverter.known()||!prefix.charConverter.known()||!prefix.stringConverter.known(){return nil,false}
 p:=&sourceScallopIntegralPrefix{prefix:prefix}
 b,known:=sourceScallopSingleArgConverter(sourceScallopByteConversion,sourceScallopNumberHandler[int8]("Byte"));if !known{return nil,false};p.byteConverter=b
 s,known:=sourceScallopSingleArgConverter(sourceScallopShortConversion,sourceScallopNumberHandler[int16]("Short"));if !known{return nil,false};p.shortConverter=s
 i,known:=sourceScallopSingleArgConverter(sourceScallopIntConversion,sourceScallopNumberHandler[int32]("Int"));if !known{return nil,false};p.intConverter=i
 l,known:=sourceScallopSingleArgConverter(sourceScallopLongConversion,sourceScallopNumberHandler[int64]("Long"));if !known{return nil,false};p.longConverter=l
 return p,true
}
