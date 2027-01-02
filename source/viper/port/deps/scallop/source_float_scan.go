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
// Actual JDK21 FloatingDecimal.readJavaFormatString decimal lane.
// OpenJDK Copyright Oracle and/or its affiliates; GPL-2.0 with Classpath
// exception; publication hold. Hexadecimal/error format/backing held.
package scallop
import("math";"unicode/utf16";"unicode/utf8";"gobra-direct/viper/rt")
type sourceScallopFloatInput interface{sourceFloatInputKnown()bool}
type sourceScallopPreparedFloat struct{d float64;f float32}
func(p *sourceScallopPreparedFloat)sourceFloatInputKnown()bool{return p!=nil}
type sourceScallopDecimalFloat struct{negative bool;decExponent int32;digits []uint16;nDigits int32}
func(p *sourceScallopDecimalFloat)sourceFloatInputKnown()bool{return p!=nil&&p.nDigits>0&&int(p.nDigits)<=len(p.digits)}
type sourceScallopPreparedFloats struct{positiveInfinity,negativeInfinity,notANumber,positiveZero,negativeZero *sourceScallopPreparedFloat}
var sourceScallopPreparedFloatsCell rt.Lazy[*sourceScallopPreparedFloats]
func sourceScallopPreparedFloatValues()*sourceScallopPreparedFloats{
 return sourceScallopPreparedFloatsCell.Get(func()*sourceScallopPreparedFloats{
  p:=&sourceScallopPreparedFloats{}
  p.positiveInfinity=&sourceScallopPreparedFloat{math.Inf(1),float32(math.Inf(1))}
  p.negativeInfinity=&sourceScallopPreparedFloat{math.Inf(-1),float32(math.Inf(-1))}
  p.notANumber=&sourceScallopPreparedFloat{math.Float64frombits(0x7ff8000000000000),math.Float32frombits(0x7fc00000)}
  p.positiveZero=&sourceScallopPreparedFloat{0,0}
  p.negativeZero=&sourceScallopPreparedFloat{math.Float64frombits(0x8000000000000000),math.Float32frombits(0x80000000)}
  return p
 })
}
func sourceScallopFloatScan(s string)(sourceScallopFloatInput,bool){
 if !utf8.ValidString(s){return nil,false}
 prepared:=sourceScallopPreparedFloatValues()
 // Java String.trim removes only chars <= 0x20 on each end.
 chars:=utf16.Encode([]rune(s));start,end:=0,len(chars)
 for start<end&&chars[start]<=0x20{start++};for end>start&&chars[end-1]<=0x20{end--}
 units:=chars[start:end]
 if len(units)==0||len(units)>1<<20{return nil,false}
 n:=int32(len(units));i:=int32(0);negative,signSeen:=false,false
 switch units[i]{case '-':negative=true;fallthrough;case '+':i++;signSeen=true}
 if i>=n{return nil,false}
 c:=units[i]
 if c=='N'{
  if n-i==3&&units[i+1]=='a'&&units[i+2]=='N'{return prepared.notANumber,true}
  return nil,false
 }
 if c=='I'{
  if n-i==8&&string(utf16.Decode(units[i:]))=="Infinity"{
   if negative{return prepared.negativeInfinity,true};return prepared.positiveInfinity,true
  }
  return nil,false
 }
 if c=='0'&&n>i+1&&(units[i+1]=='x'||units[i+1]=='X'){return nil,false}
 digits:=make([]uint16,n);decSeen:=false;var nDigits,decPt,nLeadZero,nTrailZero int32
 for i<n{
  c=units[i]
  if c=='0'{nLeadZero++
  }else if c=='.'{
   if decSeen{return nil,false}
   decPt=i;if signSeen{decPt--};decSeen=true
  }else{break}
  i++
 }
 for i<n{
  c=units[i]
  if c>='1'&&c<='9'{digits[nDigits]=c;nDigits++;nTrailZero=0
  }else if c=='0'{digits[nDigits]=c;nDigits++;nTrailZero++
  }else if c=='.'{
   if decSeen{return nil,false}
   decPt=i;if signSeen{decPt--};decSeen=true
  }else{break}
  i++
 }
 nDigits-=nTrailZero
 isZero:=nDigits==0
 if isZero&&nLeadZero==0{return nil,false}
 var decExp int32
 if decSeen{decExp=decPt-nLeadZero}else{decExp=nDigits+nTrailZero}
 if i<n&&(units[i]=='e'||units[i]=='E'){
  expSign:=int32(1);var expVal int32;expOverflow:=false
  i++;if i>=n{return nil,false}
  switch units[i]{case '-':expSign=-1;fallthrough;case '+':i++}
  expAt:=i
  for i<n{
   if expVal>=214748364{expOverflow=true}
   c=units[i];i++
   if c>='0'&&c<='9'{expVal=expVal*10+int32(c-'0')}else{i--;break}
  }
  expLimit:=int32(324)+nDigits+nTrailZero
  if expOverflow||expVal>expLimit{
   if !expOverflow&&expSign==1&&decExp<0&&expVal+decExp<expLimit{decExp+=expVal}else{decExp=expSign*expLimit}
  }else{decExp+=expSign*expVal}
  if i==expAt{return nil,false}
 }
 if i<n&&(i!=n-1||units[i]!='f'&&units[i]!='F'&&units[i]!='d'&&units[i]!='D'){return nil,false}
 if isZero{if negative{return prepared.negativeZero,true};return prepared.positiveZero,true}
 return &sourceScallopDecimalFloat{negative:negative,decExponent:decExp,digits:digits,nDigits:nDigits},true
}
