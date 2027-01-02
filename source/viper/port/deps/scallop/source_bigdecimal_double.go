// Scala 2.13.18 BigDecimal.decimal(Double) and OpenJDK 21+35
// BigDecimal(String,MathContext) selected ASCII inflated parse branch.
// Upstream EPFL/Lightbend Apache2; Oracle GPLv2 Classpath exception.
// Publication held, nonASCII/rounding/inflated-value arithmetic held.
package scallop
import "unicode/utf16"
func sourceScallopBigDecimalInflatedChars(in []uint16,offset,length int,isneg bool,mc *sourceScallopMathContext)(*sourceScallopJavaBigDecimal,bool){
 // Original allocates coeff at actual remaining length and retains
 // leading-zero special precision/idx distinction.
 coeff:=make([]uint16,length);idx:=0;var prec int32;var scl int64;dot:=false
 for ;length>0;offset,length=offset+1,length-1{
    c:=in[offset];if c>='0'&&c<='9'{
       if c=='0'{if prec==0{coeff[idx]=c;prec=1}else if idx!=0{coeff[idx]=c;idx++;prec++}}else{if prec!=1||idx!=0{prec++};coeff[idx]=c;idx++}
       if dot{scl++};continue
    }
    if c=='.'{if dot{return nil,false};dot=true;continue}
    if c!='e'&&c!='E'{return nil,false};exp,k:=sourceScallopDecimalParseExp(in,offset,length);if !k{return nil,false};scl-=exp;break
 }
 if prec==0{return nil,false};sign:=int32(1);if isneg{sign=-1}
 rb,k:=sourceScallopBigIntegerDecimalChars(coeff,sign,int(prec));if !k{return nil,false}
 rs,k:=sourceScallopBigIntegerCompactValue(rb);if !k{return nil,false}
 // Original no-rounding branch retains intVal even when actual rs
 // is compact. For Double DECIMAL128 all <=17-digit inputs are admitted.
 mcp:=mc.precision;if mcp>0&&prec>mcp{return nil,false}
 if int64(int32(scl))!=scl{return nil,false};return &sourceScallopJavaBigDecimal{scale:int32(scl),precision:prec,intCompact:rs,intVal:rb},true
}
func SourceMetricDecimalDouble(v float64)(any,bool){
 // Original Scala BigDecimal.apply(Double) → decimal(d, defaultMC)
 // then fresh JDK BigDecimal(Double.toString(d), mc), fresh wrapper.
 module:=sourceScallopBigDecimalModuleValue();mc:=module.defaultMathContext
 text:=sourceDoubleToString(v);in:=utf16.Encode([]rune(text))
 value,k:=sourceScallopJavaBigDecimalChars(in,mc);if !k{return nil,false}
 return &sourceScallopBigDecimal{bigDecimal:value,mc:mc,computedHashCode:0x5D50690F},true
}
