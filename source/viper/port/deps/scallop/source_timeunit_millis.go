// OpenJDK21 TimeUnit.java291–301 selected original toMillis.
// Oracle GPLv2 Classpath exception; publication/physical held.
package scallop
func(u *sourceScallopTimeUnit)toMillis(value int64)(int64,bool){
 if !u.known(){return 0,false};s:=u.scale
 if s<=1000000{if s==1000000{return value,true};return value/int64(u.milliRatio),true}
 m:=u.maxMillis;if value>m{return sourceScallopMaxLong,true};if value< -m{return -sourceScallopMaxLong-1,true};return value*int64(u.milliRatio),true
}
func SourceTimeUnitMinutesMillis(v int64)(int64,bool){return sourceScallopTimeUnitsValue().minute.toMillis(v)}
func SourceTimeUnitHoursMillis(v int64)(int64,bool){return sourceScallopTimeUnitsValue().hour.toMillis(v)}
