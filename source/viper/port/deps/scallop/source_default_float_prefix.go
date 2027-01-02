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
// Scallop 4.0.4 DefaultConverters.scala65–68 selected eager next
// Float then Double fields of original trait, actual source callbacks.
package scallop
type sourceScallopFloatPrefix struct{
 prefix *sourceScallopIntegralPrefix
 floatConverter *sourceScallopConverter[float32]
 doubleConverter *sourceScallopConverter[float64]
}
func newSourceScallopFloatPrefix(prefix *sourceScallopIntegralPrefix)(*sourceScallopFloatPrefix,bool){
 if prefix==nil||!prefix.byteConverter.known()||!prefix.shortConverter.known()||!prefix.intConverter.known()||!prefix.longConverter.known(){return nil,false}
 p:=&sourceScallopFloatPrefix{prefix:prefix}
 f,known:=sourceScallopSingleArgConverter(sourceScallopFloatConversion,sourceScallopNumberHandler[float32]("Float"));if !known{return nil,false};p.floatConverter=f
 x,known:=sourceScallopSingleArgConverter(sourceScallopDoubleConversion,sourceScallopNumberHandler[float64]("Double"));if !known{return nil,false};p.doubleConverter=x
 return p,true
}
