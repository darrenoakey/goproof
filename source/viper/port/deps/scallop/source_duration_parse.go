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
// Scala 2.13.18 Duration.apply(String) and StringParsers.parseLong.
// Actual selected ASCII source Character predicates; non-ASCII table
// and errors held, original Duration map owner required.
package scallop
import("gobra-direct/viper/deps/sourceoption")
func sourceScallopScalaLongOption(s string)(sourceoption.Option[int64],bool){
 var no sourceoption.Option[int64]
 for i:=0;i<len(s);i++{if s[i]>127{return no,false}}
 n:=len(s)
 if n==0{return sourceoption.None[int64](),true}
 first:=s[0]
 value:=int64(-1);if first>='0'&&first<='9'{value=int64(first-'0')}
 if n==1{
  if value> -1{return sourceoption.Some(value),true};return sourceoption.None[int64](),true
 }
 var agg int64
 positive:=true
 if value> -1{agg=-value}else if first=='+'{agg=0}else if first=='-'{agg=0;positive=false}else{return sourceoption.None[int64](),true}
 for i:=1;i<n;i++{
  if agg< -922337203685477580{return sourceoption.None[int64](),true}
  c:=s[i]
  digit:=int64(-1);if c>='0'&&c<='9'{digit=int64(c-'0')}
  if digit== -1||agg== -922337203685477580&&digit==9{return sourceoption.None[int64](),true}
  agg=agg*10-digit
 }
 if positive&&agg== -9223372036854775808{return sourceoption.None[int64](),true}
 if positive{return sourceoption.Some(-agg),true}
 return sourceoption.Some(agg),true
}
func sourceScallopASCIIWhitespace(ch byte)bool{return ch==' '||ch>=9&&ch<=13||ch>=28&&ch<=31}
func sourceScallopASCIILetter(ch byte)bool{return ch>='A'&&ch<='Z'||ch>='a'&&ch<='z'}
func sourceScallopASCIIReverse(s string)string{
 b:=make([]byte,len(s));for i:=0;i<len(s);i++{b[len(s)-1-i]=s[i]};return string(b)
}
func(m *sourceScallopDurationModule)applyString(s string)(sourceScallopDuration,bool){
 if m==nil||!m.timeUnit.Valid()||m.values==nil{return nil,false}
 // Actual String.filterNot(_.isWhitespace) full pass, selected ASCII.
 compact:=make([]byte,0,len(s))
 for i:=0;i<len(s);i++{
  ch:=s[i];if ch>127{return nil,false}
  if !sourceScallopASCIIWhitespace(ch){compact=append(compact,ch)}
 }
 s1:=string(compact)
 switch s1{
 case "Inf","PlusInf","+Inf","Duration.Inf":return m.values.inf,true
 case "MinusInf","-Inf","Duration.MinusInf":return m.values.minusInf,true
 case "Duration.Undefined":return m.values.undefined,true
 }
 reversed:=sourceScallopASCIIReverse(s1)
 i:=0;for i<len(reversed)&&sourceScallopASCIILetter(reversed[i]){i++}
 taken:=reversed[:i]
 unitName:=sourceScallopASCIIReverse(taken)
 unit,found,known:=m.timeUnit.Get(unitName);if !known{return nil,false}
 actual:=sourceoption.None[*sourceScallopTimeUnit]()
 if found{actual=sourceoption.Some(unit)}
 if actual.IsEmpty(){return nil,false} // original format error held
 u:=actual.Get()
 valueStr:=s1[:len(s1)-len(unitName)]
 value,known:=sourceScallopScalaLongOption(valueStr);if !known{return nil,false}
 duration:=sourceoption.None[sourceScallopDuration]()
 if value.IsDefined(){
  finite,known:=sourceScallopFinite(value.Get(),u);if !known{return nil,false}
  duration=sourceoption.Some[sourceScallopDuration](finite)
 }
 if duration.IsDefined(){return duration.Get(),true}
 // Original getOrElse fallback JDouble.parseDouble then unit.toNanos(1)
 // multiplication; finite/Inf/NaN handling in actual fromNanos.
 floating,known:=sourceScallopDoubleConversion(valueStr);if !known{return nil,false}
 ns,known:=u.toNanos(1);if !known{return nil,false}
 return m.values.fromDoubleNanos(float64(ns)*floating)
}
