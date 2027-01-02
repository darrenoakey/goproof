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
// Actual JDK21 BigInteger bitLength/getInt/longValue selected source
// same object integer caches. OpenJDK GPL-2.0 Classpath exception;
// publication and physical backing hold.
package scallop
import "math/bits"
func(x *sourceScallopBigInteger)bitLength()(int32,bool){
 if !sourceScallopBigIntegerKnown(x){return 0,false}
 n:=x.bitLengthPlusOne-1
 if n== -1{
  m:=x.mag.words;length:=len(m)
  if length==0{n=0}else{
   magBitLength:=int32((length-1)<<5)+int32(bits.Len32(m[0]))
   if x.signum<0{
    pow2:=bits.OnesCount32(m[0])==1
    for i:=1;i<length&&pow2;i++{pow2=m[i]==0}
    if pow2{n=magBitLength-1}else{n=magBitLength}
   }else{n=magBitLength}
  }
  x.bitLengthPlusOne=n+1
 }
 return n,true
}
func(x *sourceScallopBigInteger)firstNonzeroIntNum()(int32,bool){
 if !sourceScallopBigIntegerKnown(x)||x.signum==0{return 0,false}
 fn:=x.firstNonzeroIntNumPlusTwo-2
 if fn== -2{
  m:=x.mag.words;length:=len(m);i:=length-1
  for i>=0&&m[i]==0{i--}
  fn=int32(length-i-1);x.firstNonzeroIntNumPlusTwo=fn+2
 }
 return fn,true
}
func(x *sourceScallopBigInteger)getInt(n int32)(uint32,bool){
 if !sourceScallopBigIntegerKnown(x){return 0,false}
 if n<0{return 0,true}
 if int(n)>=len(x.mag.words){if x.signum<0{return 0xffffffff,true};return 0,true}
 magInt:=x.mag.words[len(x.mag.words)-int(n)-1]
 if x.signum>=0{return magInt,true}
 fn,known:=x.firstNonzeroIntNum();if !known{return 0,false}
 if n<=fn{return -magInt,true}
 return ^magInt,true
}
func(x *sourceScallopBigInteger)longValue()(int64,bool){
 if !sourceScallopBigIntegerKnown(x){return 0,false}
 var result uint64
 for i:=int32(1);i>=0;i--{
  part,known:=x.getInt(i);if !known{return 0,false}
  result=(result<<32)+uint64(part)
 }
 return int64(result),true
}
