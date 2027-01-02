// OpenJDK 21+35 System.c/JVM_NanoTime, os_bsd.cpp and os_posix.cpp.
// Copyright (c) Oracle and/or its affiliates, GPLv2 Classpath exception.
// Source native-boundary algorithms only. Actual OS/syscall/atomic
// witnesses and original global boot owner remain unbound.
package silver
type sourceDarwinNanoTimebase struct{numer,denom uint32}
type sourceDarwinNanoTimeNative struct{
 self *sourceDarwinNanoTimeNative
 machTimebaseInfo func(*sourceDarwinNanoTimebase)bool
 machAbsoluteTime func()(uint64,bool)
 volatileLoad func(*uint64)(uint64,bool)
 compareExchange func(*uint64,uint64,uint64)(uint64,bool) // actual observed value, not bool CAS
}
type sourceDarwinNanoTimeState struct{
 self *sourceDarwinNanoTimeState
 native *sourceDarwinNanoTimeNative
 timebase sourceDarwinNanoTimebase // original static {0,0}
 max uint64 // original static 0
 initialized bool
}
func sourceDarwinNanoTimeClockInit(s *sourceDarwinNanoTimeState,n *sourceDarwinNanoTimeNative)bool{
 // Original os::Bsd::clock_init is a boot step, not a per-call
 // initializer; actual single original global holder required.
 if s==nil||s.self!=s||s.initialized||s.native!=nil||s.timebase!=(sourceDarwinNanoTimebase{})||s.max!=0||n==nil||n.self!=n||n.machTimebaseInfo==nil||n.machAbsoluteTime==nil||n.volatileLoad==nil||n.compareExchange==nil{return false}
 if !n.machTimebaseInfo(&s.timebase)||s.timebase.denom==0{return false};s.native=n;s.initialized=true;return true
}
func(s *sourceDarwinNanoTimeState)javaTimeNanos()(int64,bool){
 if s==nil||s.self!=s||!s.initialized||s.native==nil||s.native.self!=s.native||s.timebase.denom==0{return 0,false};n:=s.native
 tm,k:=n.machAbsoluteTime();if !k{return 0,false}
 now:=(tm*uint64(s.timebase.numer))/uint64(s.timebase.denom)
 prev,k:=n.volatileLoad(&s.max);if !k{return 0,false}
 if now<=prev{return int64(prev),true}
 obsv,k:=n.compareExchange(&s.max,prev,now);if !k||obsv<prev{return 0,false}
 // Original one CAS only; on race returns actual observed newer
 // value rather than loop/retry or a subsequent unrelated load.
 if prev==obsv{return int64(now),true};return int64(obsv),true
}
func sourceDarwinSystemNanoTimeWitness(s *sourceDarwinNanoTimeState)(*sourceChopperNanoTimeWitness,bool){
 if s==nil||s.self!=s||!s.initialized{return nil,false};w:=&sourceChopperNanoTimeWitness{invoke:s.javaTimeNanos};w.self=w;return w,true
}
type sourcePosixMonotonicTimespec struct{seconds,nanos int64}
type sourcePosixNanoTimeNative struct{self *sourcePosixNanoTimeNative;clockGetTimeMonotonic func(*sourcePosixMonotonicTimespec)(int32,bool)}
func(n *sourcePosixNanoTimeNative)javaTimeNanos()(int64,bool){
 if n==nil||n.self!=n||n.clockGetTimeMonotonic==nil{return 0,false};tp:=&sourcePosixMonotonicTimespec{}
 status,k:=n.clockGetTimeMonotonic(tp);if !k||status!=0{return 0,false}
 return tp.seconds*1_000_000_000+tp.nanos,true
}
func sourcePosixSystemNanoTimeWitness(n *sourcePosixNanoTimeNative)(*sourceChopperNanoTimeWitness,bool){
 if n==nil||n.self!=n||n.clockGetTimeMonotonic==nil{return nil,false};w:=&sourceChopperNanoTimeWitness{invoke:n.javaTimeNanos};w.self=w;return w,true
}
