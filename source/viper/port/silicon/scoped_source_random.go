// Selected OpenJDK21 Random.java and Scala2.13.18 util.Random.scala.
// Original GPL2+Classpath and Apache-2.0 sources; publication held.
package silicon
const sourceJavaRandomMultiplier uint64=0x5deece66d
const sourceJavaRandomAddend uint64=0xb
const sourceJavaRandomMask uint64=(1<<48)-1
// Mandatory actual AtomicLong identity and original get/CAS/new operations;
// no native substitute, insecure random inference or fabricated seed.
type sourceRandomAtomicLong struct{self *sourceRandomAtomicLong;get func()(int64,bool);cas func(int64,int64)(bool,bool)}
func(a *sourceRandomAtomicLong)known()bool{return a!=nil&&a.self==a&&a.get!=nil&&a.cas!=nil}
type sourceJavaRandomStatics struct{self *sourceJavaRandomStatics;seedUniquifier *sourceRandomAtomicLong}
type sourceJavaRandomEffects struct{
 self *sourceJavaRandomEffects;statics *sourceJavaRandomStatics
 newAtomicLong func(int64)(*sourceRandomAtomicLong,bool)
 nanoTime func()(int64,bool)
 exactClass func(*sourceJavaRandom)(bool,bool)
}
func(w *sourceJavaRandomEffects)known()bool{return w!=nil&&w.self==w&&w.statics!=nil&&w.statics.self==w.statics&&w.statics.seedUniquifier.known()&&w.newAtomicLong!=nil&&w.nanoTime!=nil&&w.exactClass!=nil}
func sourceRandomNewStatics(newAtomicLong func(int64)(*sourceRandomAtomicLong,bool))(*sourceJavaRandomStatics,bool){
 if newAtomicLong==nil{return nil,false}
 // Original static selected seedUniquifier field construction only;
 // complete class initialization/other static fields remain witness-held.
 a,k:=newAtomicLong(8682522807148012);if !k||!a.known(){return nil,false}
 s:=&sourceJavaRandomStatics{seedUniquifier:a};s.self=s;return s,true
}
type sourceJavaRandom struct{self *sourceJavaRandom;effects *sourceJavaRandomEffects;seed *sourceRandomAtomicLong}
func sourceJavaRandomKnown(r *sourceJavaRandom)bool{return r!=nil&&r.self==r&&r.effects.known()&&r.seed.known()}
func sourceJavaSeedUniquifier(w *sourceJavaRandomEffects)(int64,bool){
 if !w.known(){return 0,false}
 for{
  current,k:=w.statics.seedUniquifier.get();if !k{return 0,false}
  next:=current*int64(1181783497276652981)
  updated,k:=w.statics.seedUniquifier.cas(current,next);if !k{return 0,false};if updated{return next,true}
 }
}
func sourceNewJavaRandom(w *sourceJavaRandomEffects)(*sourceJavaRandom,bool){
 if !w.known(){return nil,false}
 // Original no-arg delegated constructor arguments: seedUniquifier
 // then System.nanoTime before exact runtime class comparison.
 r:=&sourceJavaRandom{effects:w};r.self=r
 unique,k:=sourceJavaSeedUniquifier(w);if !k{return nil,false}
 time,k:=w.nanoTime();if !k{return nil,false};seed:=unique^time
 exact,k:=w.exactClass(r);if !k||!exact{return nil,false}
 cell,k:=w.newAtomicLong(int64((uint64(seed)^sourceJavaRandomMultiplier)&sourceJavaRandomMask));if !k||!cell.known(){return nil,false}
 r.seed=cell;return r,true
}
func sourceJavaRandomNext(r *sourceJavaRandom,bits int32)(int32,bool){
 if !sourceJavaRandomKnown(r)||bits<1||bits>32{return 0,false}
 seed:=r.seed
 for{
  old,k:=seed.get();if !k{return 0,false};next:=int64((uint64(old)*sourceJavaRandomMultiplier+sourceJavaRandomAddend)&sourceJavaRandomMask)
  updated,k:=seed.cas(old,next);if !k{return 0,false};if updated{return int32(uint64(next)>>uint32(48-bits)),true}
 }
}
func sourceJavaRandomNextInt(r *sourceJavaRandom,bound int32)(int32,bool){
 if !sourceJavaRandomKnown(r)||bound<=0{return 0,false} // original bad-bound exception held
 result,k:=sourceJavaRandomNext(r,31);if !k{return 0,false};m:=bound-1
 if bound&m==0{return int32((int64(bound)*int64(result))>>31),true}
 u:=result
 for{
  result=u%bound;if u-result+m>=0{return result,true}
  u,k=sourceJavaRandomNext(r,31);if !k{return 0,false}
 }
}
type sourceScalaRandom struct{self *sourceScalaRandom;java *sourceJavaRandom}
func sourceNewScalaRandom(w *sourceJavaRandomEffects)(*sourceScalaRandom,bool){
 // Original Random() delegated fresh java.util.Random then retained self.
 java,k:=sourceNewJavaRandom(w);if !k{return nil,false};r:=&sourceScalaRandom{java:java};r.self=r;return r,true
}
func sourceScalaRandomNextInt(r *sourceScalaRandom,bound int32)(int32,bool){if r==nil||r.self!=r{return 0,false};return sourceJavaRandomNextInt(r.java,bound)}
