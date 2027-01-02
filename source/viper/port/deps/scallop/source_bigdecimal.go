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
// Selected Scala 2.13.18 BigDecimal.exact(String) and JDK21 compact
// BigDecimal(String)/parseExp. Scala Apache 2.0 EPFL/Lightbend;
// OpenJDK GPL-2.0 Classpath exception Oracle and/or affiliates.
// Publication hold. Inflated, Unicode/errors and physical backing held.
package scallop
import("unicode/utf16";"unicode/utf8";"gobra-direct/viper/rt")
type sourceScallopRoundingMode struct{oldMode,ordinal int32}
type sourceScallopMathContext struct{precision int32;roundingMode *sourceScallopRoundingMode}
type sourceScallopMathContexts struct{
 roundingModes [8]*sourceScallopRoundingMode
 unlimited,decimal32,decimal64,decimal128 *sourceScallopMathContext
}
var sourceScallopMathContextCell rt.Lazy[*sourceScallopMathContexts]
func sourceScallopMathContextsValue()*sourceScallopMathContexts{
 return sourceScallopMathContextCell.Get(func()*sourceScallopMathContexts{
  c:=&sourceScallopMathContexts{}
  for i:=range c.roundingModes{c.roundingModes[i]=&sourceScallopRoundingMode{oldMode:int32(i),ordinal:int32(i)}}
  c.unlimited=&sourceScallopMathContext{0,c.roundingModes[4]}
  c.decimal32=&sourceScallopMathContext{7,c.roundingModes[6]}
  c.decimal64=&sourceScallopMathContext{16,c.roundingModes[6]}
  c.decimal128=&sourceScallopMathContext{34,c.roundingModes[6]}
  return c
 })
}
type sourceScallopJavaBigDecimal struct{scale,precision int32;intCompact int64;intVal *sourceScallopBigInteger}
func sourceScallopDecimalParseExp(in []uint16,offset,length int)(int64,bool){
 var exponent int64
 offset++;if offset>=len(in){return 0,false}
 ch:=in[offset];length--
 negexp:=ch=='-'
 if negexp||ch=='+'{offset++;if offset>=len(in){return 0,false};ch=in[offset];length--}
 if length<=0{return 0,false}
 for length>10&&ch=='0'{offset++;ch=in[offset];length--}
 if length>10{return 0,false}
 for {
  if ch<'0'||ch>'9'{return 0,false}
  exponent=exponent*10+int64(ch-'0')
  if length==1{break};offset++;ch=in[offset];length--
 }
 if negexp{exponent=-exponent}
 return exponent,true
}
func sourceScallopJavaBigDecimalString(s string)(*sourceScallopJavaBigDecimal,bool){
 if !utf8.ValidString(s){return nil,false}
 in:=utf16.Encode([]rune(s))
 contexts:=sourceScallopMathContextsValue()
 return sourceScallopJavaBigDecimalChars(in,contexts.unlimited)
}
func sourceScallopJavaBigDecimalChars(in []uint16,mc *sourceScallopMathContext)(*sourceScallopJavaBigDecimal,bool){
 offset,length:=0,len(in)
 if length==0||length>1<<20||mc==nil{return nil,false}
 var prec int32
 var scl,rs int64
 isneg:=false
 if in[offset]=='-'{isneg=true;offset++;length--
 }else if in[offset]=='+'{offset++;length--}
 dot:=false
 // Exact original compact selection uses remaining total char count,
 // including decimal point/exponent, not only precision.
 if length>18{return sourceScallopBigDecimalInflatedChars(in,offset,length,isneg,mc)}
 for ;length>0;offset,length=offset+1,length-1{
  ch:=in[offset]
  if ch=='0'{
   if prec==0{prec=1}else if rs!=0{rs*=10;prec++}
   if dot{scl++}
  }else if ch>='1'&&ch<='9'{
   digit:=int64(ch-'0');if prec!=1||rs!=0{prec++}
   rs=rs*10+digit;if dot{scl++}
  }else if ch=='.'{if dot{return nil,false};dot=true
  }else if ch=='e'||ch=='E'{
   exp,known:=sourceScallopDecimalParseExp(in,offset,length);if !known{return nil,false}
   scl-=exp;break
  }else{return nil,false}
 }
 if prec==0{return nil,false}
 if isneg{rs=-rs}
 mcp:=mc.precision;drop:=prec-mcp
 if mcp>0&&drop>0{return nil,false} // selected unlimited no rounding
 if int64(int32(scl))!=scl{return nil,false}
 return &sourceScallopJavaBigDecimal{scale:int32(scl),precision:prec,intCompact:rs,intVal:nil},true
}
type sourceScallopBigDecimal struct{
 bigDecimal *sourceScallopJavaBigDecimal
 mc *sourceScallopMathContext
 computedHashCode int32
}
type sourceScallopBigDecimalModule struct{
 minCached,maxCached int32
 defaultMathContext *sourceScallopMathContext
 // original small-cache lazy; actual default cache not demanded by exact.
 cache rt.Lazy[[]*sourceScallopBigDecimal]
}
var sourceScallopBigDecimalModuleCell rt.Lazy[*sourceScallopBigDecimalModule]
func sourceScallopBigDecimalModuleValue()*sourceScallopBigDecimalModule{
 return sourceScallopBigDecimalModuleCell.Get(func()*sourceScallopBigDecimalModule{m:=&sourceScallopBigDecimalModule{};m.minCached=-512;m.maxCached=512;m.defaultMathContext=sourceScallopMathContextsValue().decimal128;return m})
}
func sourceScallopBigDecimalConversion(s string)(*sourceScallopBigDecimal,bool){
 module:=sourceScallopBigDecimalModuleValue()
 repr,known:=sourceScallopJavaBigDecimalString(s);if !known{return nil,false}
 mc:=module.defaultMathContext
 if repr.precision>mc.precision{
  mc=&sourceScallopMathContext{repr.precision,sourceScallopMathContextsValue().roundingModes[6]}
 }
 return &sourceScallopBigDecimal{bigDecimal:repr,mc:mc,computedHashCode:0x5D50690F},true
}
