// Scala 2.13.18 BigDecimal.setScale and OpenJDK 21+35
// BigDecimal compact HALF_UP setScale/divideAndRound.
// EPFL/Lightbend Apache2, Oracle GPLv2 Classpath exception.
// Wider BigInteger arithmetic, overflow/errors and publication held.
package scallop
var sourceMetricLongTenPowers=[19]int64{1,10,100,1000,10000,100000,1000000,10000000,100000000,1000000000,10000000000,100000000000,1000000000000,10000000000000,100000000000000,1000000000000000,10000000000000000,100000000000000000,1000000000000000000}
var sourceMetricLongThresholds=[19]int64{0x7fffffffffffffff,0x7fffffffffffffff/10,0x7fffffffffffffff/100,0x7fffffffffffffff/1000,0x7fffffffffffffff/10000,0x7fffffffffffffff/100000,0x7fffffffffffffff/1000000,0x7fffffffffffffff/10000000,0x7fffffffffffffff/100000000,0x7fffffffffffffff/1000000000,0x7fffffffffffffff/10000000000,0x7fffffffffffffff/100000000000,0x7fffffffffffffff/1000000000000,0x7fffffffffffffff/10000000000000,0x7fffffffffffffff/100000000000000,0x7fffffffffffffff/1000000000000000,0x7fffffffffffffff/10000000000000000,0x7fffffffffffffff/100000000000000000,0x7fffffffffffffff/1000000000000000000}
func sourceMetricDecimalLongMultiplyPowerTen(v int64,n int32)int64{
 if v==0||n<=0{return v};tab,bounds:=sourceMetricLongTenPowers[:],sourceMetricLongThresholds[:];if n<int32(len(tab))&&n<int32(len(bounds)){tenpower:=tab[n];if v==1{return tenpower};abs:=v;if abs<0{abs=-abs};if abs<=bounds[n]{return v*tenpower}};return -1<<63
}
func sourceMetricDecimalCompareMagnitude(x,y int64)int32{if x<0{x=-x};if y<0{y=-y};if x<y{return -1};if x>y{return 1};return 0}
func sourceMetricDecimalHalfUpIncrement(divisor,q,r int64,qsign int32)bool{
 var cmp int32;if r<=(-1<<63)/2||r>0x7fffffffffffffff/2{cmp=1}else{cmp=sourceMetricDecimalCompareMagnitude(2*r,divisor)}
 // Original commonNeedIncrement selected ROUND_HALF_UP checks
 // cmpFracHalf before exact tie case, oddQuot argument retained.
 _=qsign;_=(q&1)!=0
 if cmp<0{return false};if cmp>0{return true};return true
}
func sourceMetricDecimalDivideAndRound(c *sourceScallopDecimalCachePrefix,dividend,divisor int64,scale int32)(*sourceScallopJavaBigDecimal,bool){
 if divisor==0{return nil,false};q:=dividend/divisor;r:=dividend%divisor
 sign:=int32(-1);if (dividend<0)==(divisor<0){sign=1}
 if r!=0{inc:=sourceMetricDecimalHalfUpIncrement(divisor,q,r,sign);if inc{q+=int64(sign)};return c.valueOfScale(q,scale),true}
 // Original preferredScale==scale in this setScale caller.
 return c.valueOfScale(q,scale),true
}
func sourceMetricJavaDecimalSetScale(x *sourceScallopJavaBigDecimal,newScale int32,mode *sourceScallopRoundingMode)(*sourceScallopJavaBigDecimal,bool){
 if x==nil||mode==nil||mode.oldMode!=4{return nil,false};roundingMode:=mode.oldMode;_ = roundingMode
 oldScale:=x.scale;if newScale==oldScale{return x,true}
 if x.intCompact== -1<<63{return nil,false}
 c:=sourceScallopDecimalCachePrefixValue()
 if x.intCompact==0{return c.zeroValueOf(newScale),true}
 rs:=x.intCompact
 if newScale>oldScale{raise:=int64(newScale)-int64(oldScale);if int64(int32(raise))!=raise{return nil,false};rs=sourceMetricDecimalLongMultiplyPowerTen(rs,int32(raise));if rs== -1<<63{return nil,false};return c.valueOfScale(rs,newScale),true}
 drop:=int64(oldScale)-int64(newScale);if int64(int32(drop))!=drop||drop>=int64(len(sourceMetricLongTenPowers)){return nil,false}
 return sourceMetricDecimalDivideAndRound(c,rs,sourceMetricLongTenPowers[drop],newScale)
}
func SourceMetricDecimalSetScale(value any,scale int32,mode any)(any,bool){
 x,k:=value.(*sourceScallopBigDecimal);if !k||x==nil||x.bigDecimal==nil||x.mc==nil{return nil,false}
 // Original Scala same-scale returns actual wrapper before mode.id.
 if x.bigDecimal.scale==scale{return x,true}
 javaMode,k:=sourceMetricJavaRoundingMode(mode);if !k{return nil,false}
 result,k:=sourceMetricJavaDecimalSetScale(x.bigDecimal,scale,javaMode);if !k{return nil,false}
 return &sourceScallopBigDecimal{bigDecimal:result,mc:x.mc,computedHashCode:0x5D50690F},true
}
