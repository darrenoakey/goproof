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
// Scala 2.13.18 Duration / FiniteDuration and JDK21 TimeUnit enum.
// Scala Apache 2.0 EPFL/Lightbend; OpenJDK GPL-2.0 Classpath exception.
// Publication hold. Actual bounded source enum field identity and
// conversion. JVM identity hash/map owner and broader methods held.
package scallop
import("gobra-direct/viper/rt";"math")
const sourceScallopMaxLong=int64(9223372036854775807)
type sourceScallopTimeUnit struct{
 ordinal int32
 name string
 scale,maxNanos,maxMicros,maxMillis,maxSecs,microRatio int64
 milliRatio,secRatio int32
}
func newSourceScallopTimeUnit(ordinal int32,name string,s int64)*sourceScallopTimeUnit{
 u:=&sourceScallopTimeUnit{ordinal:ordinal,name:name,scale:s}
 u.maxNanos=sourceScallopMaxLong/s
 if s>=1000{u.microRatio=s/1000}else{u.microRatio=1000/s};u.maxMicros=sourceScallopMaxLong/u.microRatio
 var mr int64;if s>=1000000{mr=s/1000000}else{mr=1000000/s};u.milliRatio=int32(mr);u.maxMillis=sourceScallopMaxLong/mr
 var sr int64;if s>=1000000000{sr=s/1000000000}else{sr=1000000000/s};u.secRatio=int32(sr);u.maxSecs=sourceScallopMaxLong/sr
 return u
}
type sourceScallopTimeUnits struct{nano,micro,milli,second,minute,hour,day *sourceScallopTimeUnit}
var sourceScallopTimeUnitsCell rt.Lazy[*sourceScallopTimeUnits]
func sourceScallopTimeUnitsValue()*sourceScallopTimeUnits{
 return sourceScallopTimeUnitsCell.Get(func()*sourceScallopTimeUnits{
  u:=&sourceScallopTimeUnits{}
  u.nano=newSourceScallopTimeUnit(0,"NANOSECONDS",1)
  u.micro=newSourceScallopTimeUnit(1,"MICROSECONDS",1000)
  u.milli=newSourceScallopTimeUnit(2,"MILLISECONDS",1000000)
  u.second=newSourceScallopTimeUnit(3,"SECONDS",1000000000)
  u.minute=newSourceScallopTimeUnit(4,"MINUTES",60000000000)
  u.hour=newSourceScallopTimeUnit(5,"HOURS",3600000000000)
  u.day=newSourceScallopTimeUnit(6,"DAYS",86400000000000)
  return u
 })
}
func(u *sourceScallopTimeUnit)known()bool{
 if u==nil{return false}
 actual:=sourceScallopTimeUnitsValue()
 return u==actual.nano||u==actual.micro||u==actual.milli||u==actual.second||u==actual.minute||u==actual.hour||u==actual.day
}
func(u *sourceScallopTimeUnit)toNanos(value int64)(int64,bool){
 if !u.known(){return 0,false}
 s:=u.scale
 if s==1{return value,true}
 m:=u.maxNanos
 if value>m{return sourceScallopMaxLong,true}
 if value< -m{return -sourceScallopMaxLong-1,true}
 return value*s,true
}
type sourceScallopDuration interface{durationKnown()bool}
type sourceScallopFiniteDuration struct{length int64;unit *sourceScallopTimeUnit}
func(d *sourceScallopFiniteDuration)durationKnown()bool{return d!=nil&&d.unit.known()&&sourceScallopFiniteBound(d.length,d.unit)}
type sourceScallopInfiniteDuration struct{kind uint8}
func(d *sourceScallopInfiniteDuration)durationKnown()bool{return d!=nil&&d.kind>=1&&d.kind<=3}
func sourceScallopFiniteBound(length int64,unit *sourceScallopTimeUnit)bool{
 if !unit.known(){return false}
 // Original FiniteDuration.max_* and exact stable enum matches.
 const maxNS=sourceScallopMaxLong
 const maxMicro=maxNS/1000
 const maxMilli=maxMicro/1000
 const maxS=maxMilli/1000
 const maxMin=maxS/60
 const maxH=maxMin/60
 const maxD=maxH/24
 u:=sourceScallopTimeUnitsValue()
 var max int64
 switch unit{case u.nano:max=maxNS;case u.micro:max=maxMicro;case u.milli:max=maxMilli;case u.second:max=maxS;case u.minute:max=maxMin;case u.hour:max=maxH;case u.day:max=maxD;default:return false}
 return -max<=length&&length<=max
}
func sourceScallopFinite(length int64,unit *sourceScallopTimeUnit)(*sourceScallopFiniteDuration,bool){
 if !sourceScallopFiniteBound(length,unit){return nil,false}
 return &sourceScallopFiniteDuration{length:length,unit:unit},true
}
// Actual Long fromNanos selects first coarsest exact divisor, fresh duration.
func sourceScallopDurationFromLongNanos(nanos int64)(*sourceScallopFiniteDuration,bool){
 u:=sourceScallopTimeUnitsValue()
 if nanos%86400000000000==0{return sourceScallopFinite(nanos/86400000000000,u.day)}
 if nanos%3600000000000==0{return sourceScallopFinite(nanos/3600000000000,u.hour)}
 if nanos%60000000000==0{return sourceScallopFinite(nanos/60000000000,u.minute)}
 if nanos%1000000000==0{return sourceScallopFinite(nanos/1000000000,u.second)}
 if nanos%1000000==0{return sourceScallopFinite(nanos/1000000,u.milli)}
 if nanos%1000==0{return sourceScallopFinite(nanos/1000,u.micro)}
 return sourceScallopFinite(nanos,u.nano)
}
// Original JDK Math.round(Double), not Go round (negative ties differ).
func sourceScallopJavaDoubleRound(a float64)int64{
 longBits:=int64(math.Float64bits(a))
 biasedExp:=(longBits&0x7ff0000000000000)>>52
 shift:=int64(51+1023)-biasedExp
 if shift& -64==0{
  r:=(longBits&0x000fffffffffffff)|0x0010000000000000
  if longBits<0{r=-r}
  return ((r>>shift)+1)>>1
 }
 // Original Java narrowing double -> long: NaN zero and saturation.
 if math.IsNaN(a){return 0}
 if a>=float64(sourceScallopMaxLong){return sourceScallopMaxLong}
 if a<=float64(-sourceScallopMaxLong-1){return -sourceScallopMaxLong-1}
 return int64(a)
}
type sourceScallopDurationValues struct{zero *sourceScallopFiniteDuration;undefined,inf,minusInf *sourceScallopInfiniteDuration}
func newSourceScallopDurationValues()(*sourceScallopDurationValues,bool){
 // Actual selected constructor suffix after both label maps and constants.
 u:=sourceScallopTimeUnitsValue()
 zero,known:=sourceScallopFinite(0,u.day);if !known{return nil,false}
 return &sourceScallopDurationValues{zero:zero,undefined:&sourceScallopInfiniteDuration{1},inf:&sourceScallopInfiniteDuration{2},minusInf:&sourceScallopInfiniteDuration{3}},true
}
func(v *sourceScallopDurationValues)fromDoubleNanos(nanos float64)(sourceScallopDuration,bool){
 if v==nil||!v.zero.durationKnown()||!v.undefined.durationKnown()||!v.inf.durationKnown()||!v.minusInf.durationKnown(){return nil,false}
 if math.IsInf(nanos,0){if nanos>0{return v.inf,true};return v.minusInf,true}
 if math.IsNaN(nanos){return v.undefined,true}
 if nanos>float64(sourceScallopMaxLong)||nanos<float64(-sourceScallopMaxLong-1){return nil,false}
 return sourceScallopDurationFromLongNanos(sourceScallopJavaDoubleRound(nanos))
}
