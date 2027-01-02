// Scala 2.13.18 BigDecimal.apply(Int) and OpenJDK 21+35
// BigDecimal cache/valueOf/zeroValueOf selected class prefix.
// Upstream EPFL/Lightbend Apache2, Oracle GPLv2 Classpath exception.
// Full Java class initialization, physical synchronization/publication held.
package scallop
import "gobra-direct/viper/rt"
type sourceScallopDecimalCachePrefix struct{
 self *sourceScallopDecimalCachePrefix
 inflatedBigInt *sourceScallopBigInteger
 zeroThroughTen [11]*sourceScallopJavaBigDecimal
 zeroScaledBy [16]*sourceScallopJavaBigDecimal
 zero,one,two,ten,oneTenth,oneHalf *sourceScallopJavaBigDecimal
}
var sourceScallopDecimalCachePrefixCell rt.Lazy[*sourceScallopDecimalCachePrefix]
func sourceScallopDecimalCachePrefixValue()*sourceScallopDecimalCachePrefix{
 return sourceScallopDecimalCachePrefixCell.Get(func()*sourceScallopDecimalCachePrefix{
    c:=&sourceScallopDecimalCachePrefix{};c.self=c
    // Original first nonconstant INFLATED_BIGINT before cache arrays.
    c.inflatedBigInt=sourceScallopBigIntegerValueOf(-1<<63)
    for i:=0;i<=10;i++{var b *sourceScallopBigInteger
       switch i{case 0:b=sourceScallopBigZero();case 1,2,10:b=sourceScallopBigIntegerConstants().pos[i];default:b=sourceScallopBigIntegerValueOf(int64(i))}
       prec:=int32(1);if i==10{prec=2};c.zeroThroughTen[i]=&sourceScallopJavaBigDecimal{intVal:b,intCompact:int64(i),scale:0,precision:prec}
    }
    c.zeroScaledBy[0]=c.zeroThroughTen[0]
    for i:=1;i<16;i++{c.zeroScaledBy[i]=&sourceScallopJavaBigDecimal{intVal:sourceScallopBigZero(),intCompact:0,scale:int32(i),precision:1}}
    c.zero=c.zeroThroughTen[0];c.one=c.zeroThroughTen[1];c.two=c.zeroThroughTen[2];c.ten=c.zeroThroughTen[10]
    c.oneTenth=c.valueOfScale(1,1);c.oneHalf=c.valueOfScale(5,1);return c
 })
}
func(c *sourceScallopDecimalCachePrefix)zeroValueOf(scale int32)*sourceScallopJavaBigDecimal{
 if scale>=0&&scale<int32(len(c.zeroScaledBy)){return c.zeroScaledBy[scale]};return &sourceScallopJavaBigDecimal{intVal:sourceScallopBigZero(),intCompact:0,scale:scale,precision:1}
}
func(c *sourceScallopDecimalCachePrefix)valueOf(v int64)*sourceScallopJavaBigDecimal{
 if v>=0&&v<int64(len(c.zeroThroughTen)){return c.zeroThroughTen[v]}
 if v!= -1<<63{return &sourceScallopJavaBigDecimal{intCompact:v,scale:0,precision:0}}
 return &sourceScallopJavaBigDecimal{intVal:c.inflatedBigInt,intCompact:v,scale:0,precision:0}
}
func(c *sourceScallopDecimalCachePrefix)valueOfScale(v int64,scale int32)*sourceScallopJavaBigDecimal{
 if scale==0{return c.valueOf(v)};if v==0{return c.zeroValueOf(scale)}
 var b *sourceScallopBigInteger;if v== -1<<63{b=c.inflatedBigInt}
 return &sourceScallopJavaBigDecimal{intVal:b,intCompact:v,scale:scale,precision:0}
}
func SourceMetricDecimalInt(i int32)(any,bool){
 m:=sourceScallopBigDecimalModuleValue();mc:=m.defaultMathContext
 // Original apply(i, defaultMathContext) stable context, selected
 // same cached range. Actual cache getter demanded independently for
 // lookup and assignment, no new wrapper on subsequent same i.
 if i<m.minCached||i>m.maxCached{return nil,false}
 offset:=i-m.minCached
 cache:=func()[]*sourceScallopBigDecimal{return m.cache.Get(func()[]*sourceScallopBigDecimal{return make([]*sourceScallopBigDecimal,m.maxCached-m.minCached+1)})}
 n:=cache()[offset]
 if n==nil{value:=sourceScallopDecimalCachePrefixValue().valueOf(int64(i));n=&sourceScallopBigDecimal{bigDecimal:value,mc:mc,computedHashCode:0x5D50690F};cache()[offset]=n}
 return n,true
}
