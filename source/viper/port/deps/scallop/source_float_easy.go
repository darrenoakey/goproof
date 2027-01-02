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
// Actual JDK21 FloatingDecimal.ASCIIToBinaryBuffer doubleValue/floatValue
// easy cases and early overflow/underflow terminal guards. GPL-2.0
// Classpath exception, Oracle and/or affiliates; publication hold.
// FDBigInteger hard adjustment/backing and hexadecimal input held.
package scallop
import "math"
var sourceScallopSmall10Pow=[23]float64{1e0,1e1,1e2,1e3,1e4,1e5,1e6,1e7,1e8,1e9,1e10,1e11,1e12,1e13,1e14,1e15,1e16,1e17,1e18,1e19,1e20,1e21,1e22}
var sourceScallopSingleSmall10Pow=[11]float32{1e0,1e1,1e2,1e3,1e4,1e5,1e6,1e7,1e8,1e9,1e10}
func sourceScallopFloatSign(d float32,neg bool)float32{if neg{return -d};return d}
func sourceScallopDoubleSign(d float64,neg bool)float64{if neg{return -d};return d}
func(p *sourceScallopDecimalFloat)doubleValue()(float64,bool){
 if !p.sourceFloatInputKnown(){return 0,false}
 kDigits:=p.nDigits;if kDigits>16{kDigits=16}
 iValue:=int32(p.digits[0]-'0')
 iDigits:=kDigits;if iDigits>9{iDigits=9}
 for i:=int32(1);i<iDigits;i++{iValue=iValue*10+int32(p.digits[i]-'0')}
 lValue:=int64(iValue)
 for i:=iDigits;i<kDigits;i++{lValue=lValue*10+int64(p.digits[i]-'0')}
 dValue:=float64(lValue);exp:=p.decExponent-kDigits
 if p.nDigits<=15{
  if exp==0||dValue==0{return sourceScallopDoubleSign(dValue,p.negative),true}
  if exp>=0{
   if exp<=22{return sourceScallopDoubleSign(dValue*sourceScallopSmall10Pow[exp],p.negative),true}
   slop:=15-kDigits
   if exp<=22+slop{
    dValue*=sourceScallopSmall10Pow[slop]
    rValue:=dValue*sourceScallopSmall10Pow[exp-slop]
    return sourceScallopDoubleSign(rValue,p.negative),true
   }
  }else if exp>=-22{return sourceScallopDoubleSign(dValue/sourceScallopSmall10Pow[-exp],p.negative),true}
 }
 if exp>0&&p.decExponent>309{return sourceScallopDoubleSign(math.Inf(1),p.negative),true}
 if exp<0&&p.decExponent< -325{return sourceScallopDoubleSign(0,p.negative),true}
 return 0,false
}
func(p *sourceScallopDecimalFloat)floatValue()(float32,bool){
 if !p.sourceFloatInputKnown(){return 0,false}
 kDigits:=p.nDigits;if kDigits>8{kDigits=8}
 iValue:=int32(p.digits[0]-'0')
 for i:=int32(1);i<kDigits;i++{iValue=iValue*10+int32(p.digits[i]-'0')}
 fValue:=float32(iValue);exp:=p.decExponent-kDigits
 if p.nDigits<=7{
  if exp==0||fValue==0{return sourceScallopFloatSign(fValue,p.negative),true}
  if exp>=0{
   if exp<=10{fValue*=sourceScallopSingleSmall10Pow[exp];return sourceScallopFloatSign(fValue,p.negative),true}
   slop:=7-kDigits
   if exp<=10+slop{
    fValue*=sourceScallopSingleSmall10Pow[slop]
    fValue*=sourceScallopSingleSmall10Pow[exp-slop]
    return sourceScallopFloatSign(fValue,p.negative),true
   }
  }else if exp>=-10{fValue/=sourceScallopSingleSmall10Pow[-exp];return sourceScallopFloatSign(fValue,p.negative),true}
 }else if p.decExponent>=p.nDigits&&p.nDigits+p.decExponent<=15{
  lValue:=int64(iValue)
  for i:=kDigits;i<p.nDigits;i++{lValue=lValue*10+int64(p.digits[i]-'0')}
  dValue:=float64(lValue);exp=p.decExponent-p.nDigits
  dValue*=sourceScallopSmall10Pow[exp]
  fValue=float32(dValue)
  return sourceScallopFloatSign(fValue,p.negative),true
 }
 if exp>0&&p.decExponent>39{return sourceScallopFloatSign(float32(math.Inf(1)),p.negative),true}
 if exp<0&&p.decExponent< -46{return sourceScallopFloatSign(0,p.negative),true}
 return 0,false
}
func sourceScallopFloatConversion(s string)(float32,bool){
 in,known:=sourceScallopFloatScan(s);if !known||!in.sourceFloatInputKnown(){return 0,false}
 switch p:=in.(type){case *sourceScallopPreparedFloat:return p.f,true;case *sourceScallopDecimalFloat:return p.floatValue()}
 return 0,false
}
func sourceScallopDoubleConversion(s string)(float64,bool){
 in,known:=sourceScallopFloatScan(s);if !known||!in.sourceFloatInputKnown(){return 0,false}
 switch p:=in.(type){case *sourceScallopPreparedFloat:return p.d,true;case *sourceScallopDecimalFloat:return p.doubleValue()}
 return 0,false
}
