// OpenJDK 21+35 System.c/JVM_CurrentTimeMillis and os_posix.cpp.
// Oracle GPLv2 Classpath exception. Source algorithm only; actual
// CLOCK_REALTIME native witness and physical timespec held.
package silver
type SourcePosixRealtimeTimespec struct{Seconds,Nanos int64}
type SourcePosixCurrentMillisNative struct{
 self *SourcePosixCurrentMillisNative
 clockGetTimeRealtime func(*SourcePosixRealtimeTimespec)(int32,bool)
}
func NewSourcePosixCurrentMillisNative(actualClockGetTimeRealtime func(*SourcePosixRealtimeTimespec)(int32,bool))(*SourcePosixCurrentMillisNative,bool){
 if actualClockGetTimeRealtime==nil{return nil,false}
 n:=&SourcePosixCurrentMillisNative{clockGetTimeRealtime:actualClockGetTimeRealtime};n.self=n;return n,true
}
func(n *SourcePosixCurrentMillisNative)javaTimeMillis()(int64,bool){
 if n==nil||n.self!=n||n.clockGetTimeRealtime==nil{return 0,false}
 ts:=&SourcePosixRealtimeTimespec{}
 status,k:=n.clockGetTimeRealtime(ts);if !k||status!=0{return 0,false}
 return ts.Seconds*1000+ts.Nanos/1000000,true
}
func ScopedSourceSystemCurrentMillis(n *SourcePosixCurrentMillisNative)(func()(int64,bool),bool){
 if n==nil||n.self!=n||n.clockGetTimeRealtime==nil{return nil,false}
 return n.javaTimeMillis,true
}
