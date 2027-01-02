// Source: OpenJDK 21+35 jdk.internal.math.DoubleToDecimal.java,
// java.lang.Double, Math.multiplyHigh, Long/Integer.numberOfLeadingZeros.
// Copyright (c) 2021, 2023, Oracle and/or its affiliates.
// GPLv2 with Classpath exception; publication/interoperability held.
// Actual selected Double.toString path, FormattedFPDecimal/Appendable
// overloads and Java String physical backing held.
package scallop
import "math"
func sourceDecimalMultiplyHigh(x,y int64)int64{
 x1:=x>>32;x2:=x&0xffffffff;y1:=y>>32;y2:=y&0xffffffff
 z2:=x2*y2;t:=x1*y2+int64(uint64(z2)>>32);z1:=t&0xffffffff;z0:=t>>32;z1+=x2*y1;return x1*y1+z0+(z1>>32)
}
func sourceDecimalIntLeadingZeros(i int32)int32{
 if i<=0{if i==0{return 32};return 0};n:=int32(31)
 if i>=1<<16{n-=16;i=int32(uint32(i)>>16)};if i>=1<<8{n-=8;i=int32(uint32(i)>>8)};if i>=1<<4{n-=4;i=int32(uint32(i)>>4)};if i>=1<<2{n-=2;i=int32(uint32(i)>>2)};return n-int32(uint32(i)>>1)
}
func sourceDecimalLongLeadingZeros(i int64)int32{x:=int32(uint64(i)>>32);if x==0{return 32+sourceDecimalIntLeadingZeros(int32(i))};return sourceDecimalIntLeadingZeros(x)}
type sourceDoubleToDecimal struct{bytes []byte;index int32}
func(d *sourceDoubleToDecimal)append(c int32){d.index++;d.bytes[d.index]=byte(c)}
func(d *sourceDoubleToDecimal)appendDigit(v int32){d.index++;d.bytes[d.index]=byte('0'+v)}
func sourceDoubleToString(v float64)string{
 d:=&sourceDoubleToDecimal{bytes:make([]byte,24)}
 switch d.toDecimal(v){case 0:return string(d.bytes[:d.index+1]);case 1:return "0.0";case 2:return "-0.0";case 3:return "Infinity";case 4:return "-Infinity";default:return "NaN"}
}
func(d *sourceDoubleToDecimal)toDecimal(v float64)int32{
 bits:=int64(math.Float64bits(v));t:=bits&((1<<52)-1);bq:=int32(uint64(bits)>>52)&2047
 if bq<2047{
    d.index=-1;if bits<0{d.append('-')}
    if bq!=0{mq:=int32(1075)-bq;c:=int64(1<<52)|t
       if 0<mq&&mq<53{f:=c>>uint(mq);if f<<uint(mq)==c{return d.toChars(f,0)}}
       return d.toDecimalParts(-mq,c,0)
    }
    if t!=0{if t<3{return d.toDecimalParts(-1074,10*t,-1)};return d.toDecimalParts(-1074,t,0)}
    if bits==0{return 1};return 2
 };if t!=0{return 5};if bits>0{return 3};return 4
}
func(d *sourceDoubleToDecimal)toDecimalParts(q int32,c int64,dk int32)int32{
 out:=int64(int32(c)&1);cb:=c<<2;cbr:=cb+2;var cbl int64;var k int32
 if c!=1<<52||q==-1074{cbl=cb-2;k=sourceDecimalFlog10Pow2(q)}else{cbl=cb-1;k=sourceDecimalFlog10ThreeQuartersPow2(q)}
 h:=q+sourceDecimalFlog2Pow10(-k)+2;g1:=sourceDecimalG1(k);g0:=sourceDecimalG0(k)
 vb:=sourceDecimalRop(g1,g0,cb<<(uint(h)&63));vbl:=sourceDecimalRop(g1,g0,cbl<<(uint(h)&63));vbr:=sourceDecimalRop(g1,g0,cbr<<(uint(h)&63))
 s:=vb>>2
 if s>=100{sp10:=10*sourceDecimalMultiplyHigh(s,115_292_150_460_684_698<<4);tp10:=sp10+10;upin:=vbl+out<=sp10<<2;wpin:=(tp10<<2)+out<=vbr
    if upin!=wpin{if upin{return d.toChars(sp10,k)};return d.toChars(tp10,k)}
 }
 t:=s+1;uin:=vbl+out<=s<<2;win:=(t<<2)+out<=vbr
 if uin!=win{if uin{return d.toChars(s,k+dk)};return d.toChars(t,k+dk)}
 cmp:=vb-((s+t)<<1);if cmp<0||cmp==0&&(s&1)==0{return d.toChars(s,k+dk)};return d.toChars(t,k+dk)
}
func sourceDecimalRop(g1,g0,cp int64)int64{
 x1:=sourceDecimalMultiplyHigh(g0,cp);y0:=g1*cp;y1:=sourceDecimalMultiplyHigh(g1,cp);z:=int64(uint64(y0)>>1)+x1;vbp:=y1+int64(uint64(z)>>63)
 return vbp|int64(uint64((z&0x7fffffffffffffff)+int64(0x7fffffffffffffff))>>63)
}
func(d *sourceDoubleToDecimal)toChars(f int64,e int32)int32{
 length:=sourceDecimalFlog10Pow2(64-sourceDecimalLongLeadingZeros(f));if f>=sourceDecimalPow10[length]{length++}
 f*=sourceDecimalPow10[17-length];e+=length
 hm:=int64(uint64(sourceDecimalMultiplyHigh(f,193_428_131_138_340_668))>>20);l:=int32(f-100_000_000*hm);h:=int32(uint64(hm*1_441_151_881)>>57);m:=int32(hm-int64(100_000_000*h))
 if 0<e&&e<=7{return d.toChars1(h,m,l,e)};if -3<e&&e<=0{return d.toChars2(h,m,l,e)};return d.toChars3(h,m,l,e)
}
func(d *sourceDoubleToDecimal)toChars1(h,m,l,e int32)int32{
 d.appendDigit(h);y:=sourceDecimalY(m);var t int32;i:=int32(1)
 for ;i<e;i++{t=10*y;d.appendDigit(int32(uint32(t)>>28));y=t&((1<<28)-1)}
 d.append('.');for ;i<=8;i++{t=10*y;d.appendDigit(int32(uint32(t)>>28));y=t&((1<<28)-1)};d.lowDigits(l);return 0
}
func(d *sourceDoubleToDecimal)toChars2(h,m,l,e int32)int32{d.appendDigit(0);d.append('.');for ;e<0;e++{d.appendDigit(0)};d.appendDigit(h);d.append8Digits(m);d.lowDigits(l);return 0}
func(d *sourceDoubleToDecimal)toChars3(h,m,l,e int32)int32{d.appendDigit(h);d.append('.');d.append8Digits(m);d.lowDigits(l);d.exponent(e-1);return 0}
func(d *sourceDoubleToDecimal)lowDigits(l int32){if l!=0{d.append8Digits(l)};d.removeTrailingZeroes()}
func(d *sourceDoubleToDecimal)append8Digits(m int32){y:=sourceDecimalY(m);for i:=0;i<8;i++{t:=10*y;d.appendDigit(int32(uint32(t)>>28));y=t&((1<<28)-1)}}
func(d *sourceDoubleToDecimal)removeTrailingZeroes(){for d.bytes[d.index]=='0'{d.index--};if d.bytes[d.index]=='.'{d.index++}}
func sourceDecimalY(a int32)int32{return int32(uint64(sourceDecimalMultiplyHigh(int64(a+1)<<28,193_428_131_138_340_668))>>20)-1}
func(d *sourceDoubleToDecimal)exponent(e int32){d.append('E');if e<0{d.append('-');e=-e};if e<10{d.appendDigit(e);return};var x int32;if e>=100{x=int32(uint32(e*1311)>>17);d.appendDigit(x);e-=100*x};x=int32(uint32(e*103)>>10);d.appendDigit(x);d.appendDigit(e-10*x)}
