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
// Actual Scala 2.13.18 StringOps.toByte/toShort/toInt/toLong delegate
// JDK 21 Byte/Short/Integer/Long parse at radix10. Source OpenJDK
// Copyright Oracle and/or its affiliates; GPL-2.0 with Classpath exception.
// Publication/licensing hold. Only successful ASCII numeric inputs;
// non-ASCII Character.digit, NumberFormatException and Try recovery held.
package scallop
import("unicode/utf8";"unicode/utf16")
type sourceScallopSignedInteger interface{~int32|~int64}
func sourceScallopSignedParse[T sourceScallopSignedInteger](s string,minimum,maximum T)(T,bool){
 if !utf8.ValidString(s){return 0,false}
 units:=utf16.Encode([]rune(s))
 negative:=false
 i,lenUnits:=0,len(units)
 limit:=-maximum
 if lenUnits==0{return 0,false}
 first:=units[0]
 if first<'0'{
  if first=='-'{negative=true;limit=minimum}else if first!='+'{return 0,false}
  if lenUnits==1{return 0,false}
  i++
 }
 multmin:=limit/10
 var result T
 for i<lenUnits{
  ch:=units[i];i++
  if ch<'0'||ch>'9'{return 0,false}
  digit:=T(ch-'0')
  if result<multmin{return 0,false}
  result*=10
  if result<limit+digit{return 0,false}
  result-=digit
 }
 if negative{return result,true};return -result,true
}
func sourceScallopIntConversion(s string)(int32,bool){return sourceScallopSignedParse(s,int32(-2147483648),int32(2147483647))}
func sourceScallopLongConversion(s string)(int64,bool){return sourceScallopSignedParse(s,int64(-9223372036854775808),int64(9223372036854775807))}
func sourceScallopByteConversion(s string)(int8,bool){
 n,known:=sourceScallopIntConversion(s);if !known||n< -128||n>127{return 0,false};return int8(n),true
}
func sourceScallopShortConversion(s string)(int16,bool){
 n,known:=sourceScallopIntConversion(s);if !known||n< -32768||n>32767{return 0,false};return int16(n),true
}
