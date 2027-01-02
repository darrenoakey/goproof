// OpenJDK 21+35 BigInteger.java private decimal char[] constructor.
// Copyright (c) Oracle and/or its affiliates. GPLv2 Classpath exception.
// Selected ASCII source, Unicode/error/physical backing/publication held.
package scallop
func sourceScallopBigIntegerParseChars(chars []uint16,start,end int)(uint32,bool){
 if start<0||end>len(chars)||start>=end{return 0,false}
 digit:=func(c uint16)(int32,bool){if c<'0'||c>'9'{return -1,false};return int32(c-'0'),true}
 result,k:=digit(chars[start]);start++;if !k{return 0,false}
 for i:=start;i<end;i++{v,k:=digit(chars[i]);if !k{return 0,false};result=10*result+v};return uint32(result),true
}
func sourceScallopBigIntegerDecimalChars(chars []uint16,sign int32,n int)(*sourceScallopBigInteger,bool){
 if n<0||n>len(chars)||n>1<<20||(sign!=1&&sign!=-1){return nil,false}
 cursor:=0
 for cursor<n&&chars[cursor]=='0'{cursor++}
 x:=&sourceScallopBigInteger{}
 if cursor==n{x.signum=0;x.mag=sourceScallopBigZero().mag;return x,true}
 numDigits:=n-cursor;x.signum=sign;numWords:=1
 if n>=10{numBits:=((int64(numDigits)*3402)>>10)+1;if numBits+31>=1<<32{return nil,false};numWords=int(uint32(numBits+31)>>5)}
 magnitude:=&sourceScallopBigMagnitude{words:make([]uint32,numWords)}
 first:=numDigits%9;if first==0{first=9};start:=cursor;cursor+=first
 value,k:=sourceScallopBigIntegerParseChars(chars,start,cursor);if !k{return nil,false};magnitude.words[numWords-1]=value
 for cursor<n{start=cursor;cursor+=9;v,k:=sourceScallopBigIntegerParseChars(chars,start,cursor);if !k{return nil,false};sourceScallopDestructiveMulAdd(magnitude.words,1000000000,v)}
 x.mag=sourceScallopTrustedStripLeadingZeroWords(magnitude);return x,sourceScallopBigIntegerKnown(x)
}
func sourceScallopBigIntegerCompactValue(x *sourceScallopBigInteger)(int64,bool){
 if !sourceScallopBigIntegerKnown(x){return 0,false};m:=x.mag.words;n:=len(m);if n==0{return 0,true};d:=int32(m[0]);if n>2||n==2&&d<0{return -1<<63,true}
 var u int64;if n==2{u=int64(m[1])+(int64(d)<<32)}else{u=int64(m[0])};if x.signum<0{u=-u};return u,true
}
