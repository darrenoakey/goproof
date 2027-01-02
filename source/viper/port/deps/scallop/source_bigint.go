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
// Scala 2.13.18 BigInt.scala object selected cache and String apply;
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// JDK21 BigInteger valueOf selected path GPL-2.0 Classpath exception.
// Private marked owner only, native BigInt interop/static backing held.
package scallop
import "gobra-direct/viper/rt"
type sourceScallopBigConstants struct{pos,neg [17]*sourceScallopBigInteger}
var sourceScallopBigConstantsCell rt.Lazy[*sourceScallopBigConstants]
func sourceScallopBigIntegerConstants()*sourceScallopBigConstants{
 return sourceScallopBigConstantsCell.Get(func()*sourceScallopBigConstants{
  c:=&sourceScallopBigConstants{}
  for i:=1;i<=16;i++{
   // Original pos/neg constant pair shares the same actual mag.
   magnitude:=&sourceScallopBigMagnitude{words:[]uint32{uint32(i)}}
   c.pos[i]=&sourceScallopBigInteger{signum:1,mag:magnitude}
   c.neg[i]=&sourceScallopBigInteger{signum:-1,mag:magnitude}
  }
  return c
 })
}
func sourceScallopBigIntegerValueOf(value int64)*sourceScallopBigInteger{
 constants:=sourceScallopBigIntegerConstants()
 if value==0{return sourceScallopBigZero()}
 if value>0&&value<=16{return constants.pos[value]}
 if value<0&&value>=-16{return constants.neg[-value]}
 var signum int32=1
 if value<0{value=-value;signum=-1}
 high:=uint32(uint64(value)>>32)
 var words []uint32
 if high==0{words=[]uint32{uint32(value)}}else{words=[]uint32{high,uint32(value)}}
 return &sourceScallopBigInteger{signum:signum,mag:&sourceScallopBigMagnitude{words:words}}
}
type sourceScallopBigInt struct{bigInteger *sourceScallopBigInteger;long int64}
type sourceScallopBigIntModule struct{
 longMinValueBigInteger *sourceScallopBigInteger
 longMinValue *sourceScallopBigInt
 minCached,maxCached int32
 cache []*sourceScallopBigInt
 minusOne *sourceScallopBigInteger
}
var sourceScallopBigIntModuleCell rt.Lazy[*sourceScallopBigIntModule]
var sourceScallopBigIntPublished *sourceScallopBigIntModule
func sourceScallopBigIntModuleValue()*sourceScallopBigIntModule{
 return sourceScallopBigIntModuleCell.Get(func()*sourceScallopBigIntModule{
  m:=&sourceScallopBigIntModule{}
  m.longMinValueBigInteger=sourceScallopBigIntegerValueOf(-9223372036854775808)
  m.longMinValue=&sourceScallopBigInt{m.longMinValueBigInteger,-9223372036854775808}
  m.minCached=-1024;m.maxCached=1024
  m.cache=make([]*sourceScallopBigInt,m.maxCached-m.minCached+1)
  m.minusOne=sourceScallopBigIntegerValueOf(-1)
  sourceScallopBigIntPublished=m
  return m
 })
}
func(m *sourceScallopBigIntModule)getCached(i int32)*sourceScallopBigInt{
 offset:=i-m.minCached
 n:=m.cache[offset]
 if n==nil{n=&sourceScallopBigInt{nil,int64(i)};m.cache[offset]=n}
 return n
}
func(m *sourceScallopBigIntModule)applyBigInteger(x *sourceScallopBigInteger)(*sourceScallopBigInt,bool){
 if m==nil||!sourceScallopBigIntegerKnown(x){return nil,false}
 length,known:=x.bitLength();if !known{return nil,false}
 if length<=63{
  l,known:=x.longValue();if !known{return nil,false}
  if int64(m.minCached)<=l&&l<=int64(m.maxCached){return m.getCached(int32(l)),true}
  // Original apply(BigInteger) does not use cached Long.MinValue wrapper.
  return &sourceScallopBigInt{x,l},true
 }
 return &sourceScallopBigInt{x,-9223372036854775808},true
}
func sourceScallopBigIntConversion(s string)(*sourceScallopBigInt,bool){
 m:=sourceScallopBigIntModuleValue()
 x,known:=sourceScallopBigIntegerDecimal(s);if !known{return nil,false}
 return m.applyBigInteger(x)
}
