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
// Actual JDK21 BigInteger(String,10) selected ASCII source constructor.
// OpenJDK Oracle and/or affiliates GPL-2.0 Classpath exception; publication
// hold. Other radix/Unicode digit table/exceptional MAX_MAG_LENGTH held.
package scallop
import("unicode/utf8";"unicode/utf16";"strings";"gobra-direct/viper/rt")
type sourceScallopBigMagnitude struct{words []uint32}
type sourceScallopBigInteger struct{signum int32;mag *sourceScallopBigMagnitude;bitLengthPlusOne,firstNonzeroIntNumPlusTwo int32}
var sourceScallopBigZeroCell rt.Lazy[*sourceScallopBigInteger]
func sourceScallopBigZero()*sourceScallopBigInteger{
 return sourceScallopBigZeroCell.Get(func()*sourceScallopBigInteger{return &sourceScallopBigInteger{signum:0,mag:&sourceScallopBigMagnitude{words:make([]uint32,0)}}})
}
func sourceScallopBigIntegerKnown(x *sourceScallopBigInteger)bool{
 if x==nil||x.mag==nil||x.signum< -1||x.signum>1{return false}
 if len(x.mag.words)==0{return x.signum==0}
 return x.signum!=0&&x.mag.words[0]!=0
}
func sourceScallopDestructiveMulAdd(x []uint32,y,z uint32){
 ylong,zlong:=uint64(y),uint64(z)
 var product,carry uint64
 for i:=len(x)-1;i>=0;i--{product=ylong*uint64(x[i])+carry;x[i]=uint32(product);carry=product>>32}
 sum:=uint64(x[len(x)-1])+zlong;x[len(x)-1]=uint32(sum);carry=sum>>32
 for i:=len(x)-2;i>=0;i--{sum=uint64(x[i])+carry;x[i]=uint32(sum);carry=sum>>32}
}
func sourceScallopTrustedStripLeadingZeroWords(m *sourceScallopBigMagnitude)*sourceScallopBigMagnitude{
 keep:=0;for keep<len(m.words)&&m.words[keep]==0{keep++}
 if keep==0{return m}
 out:=make([]uint32,len(m.words)-keep);copy(out,m.words[keep:])
 return &sourceScallopBigMagnitude{words:out}
}
func sourceScallopBigIntegerDecimal(s string)(*sourceScallopBigInteger,bool){
 if !utf8.ValidString(s){return nil,false}
 units:=utf16.Encode([]rune(s));n:=len(units)
 if n==0||n>1<<20{return nil,false}
 // ASCII selected guard allows exact substring offsets/lastIndexOf.
 for _,ch:=range units{if ch>127{return nil,false}}
 cursor:=0;sign:=int32(1)
 index1,index2:=strings.LastIndex(s,"-"),strings.LastIndex(s,"+")
 if index1>=0{if index1!=0||index2>=0{return nil,false};sign=-1;cursor=1
 }else if index2>=0{if index2!=0{return nil,false};cursor=1}
 if cursor==n{return nil,false}
 for cursor<n&&units[cursor]=='0'{cursor++}
 x:=&sourceScallopBigInteger{}
 if cursor==n{x.signum=0;x.mag=sourceScallopBigZero().mag;return x,true}
 numDigits:=n-cursor;x.signum=sign
 numBits:=((int64(numDigits)*3402)>>10)+1
 if numBits+31>=1<<32{return nil,false}
 numWords:=int(uint32(numBits+31)>>5)
 magnitude:=&sourceScallopBigMagnitude{words:make([]uint32,numWords)}
 firstGroupLen:=numDigits%9;if firstGroupLen==0{firstGroupLen=9}
 group:=s[cursor:cursor+firstGroupLen];cursor+=firstGroupLen
 value,known:=sourceScallopIntConversion(group);if !known||value<0{return nil,false};magnitude.words[numWords-1]=uint32(value)
 for cursor<n{
  group=s[cursor:cursor+9];cursor+=9
  groupValue,known:=sourceScallopIntConversion(group);if !known||groupValue<0{return nil,false}
  sourceScallopDestructiveMulAdd(magnitude.words,1000000000,uint32(groupValue))
 }
 x.mag=sourceScallopTrustedStripLeadingZeroWords(magnitude)
 return x,sourceScallopBigIntegerKnown(x)
}
