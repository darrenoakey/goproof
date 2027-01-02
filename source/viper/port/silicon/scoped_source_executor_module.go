// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Executor.scala50–60 original singleton eager counter and HashSet.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
type sourceExecutorModuleWitness struct{
 self *sourceExecutorModuleWitness
 module func(*ExecutorT)(first,known bool)
 atomicClass func()bool
 newAtomicZero func()(any,bool)
 atomicKnown func(any)bool
 incrementAndGet func(any)(int32,bool)
 hashSetModule,emptyVarargs func()bool
}
type sourceExecutorModuleOwner struct{
 self *ExecutorT;w *sourceExecutorModuleWitness
 atomic any;expected int32
 debugKnown,debug bool
 complete *scalachamp.SourceDistinctSet[int32]
}
func sourceExecutorModuleKnown(x *ExecutorT,w *sourceExecutorModuleWitness)bool{
 return x==Executor&&x.Self()==x&&w!=nil&&w.self==w&&x.sourceExecutor!=nil&&x.sourceExecutor.self==x&&x.sourceExecutor.w==w&&!x.sourceNativeExecutor&&w.atomicKnown!=nil&&w.atomicKnown(x.sourceExecutor.atomic)&&x.sourceExecutor.complete!=nil
}
func sourceExecutorModule(w *sourceExecutorModuleWitness)(*ExecutorT,bool){
 if w==nil||w.self!=w||w.module==nil||w.atomicClass==nil||w.newAtomicZero==nil||w.atomicKnown==nil||w.incrementAndGet==nil||w.hashSetModule==nil||w.emptyVarargs==nil{return nil,false}
 x:=Executor;first,k:=w.module(x);if !k{return nil,false}
 if first{
  if x.sourceExecutor!=nil||x.sourceNativeExecutor||!w.atomicClass(){return nil,false}
  atomic,k:=w.newAtomicZero();if !k||atomic==nil||!w.atomicKnown(atomic)||!w.hashSetModule()||!w.emptyVarargs(){return nil,false}
  keys,k:=scalachamp.NewOps(func(a int32)(uint32,bool){return uint32(a),true},func(a,b int32)(bool,bool){return a==b,true},func(a,b int32)(bool,bool){return a==b,true});if !k{return nil,false}
  complete,k:=scalachamp.NewSourceDistinctSet(keys);if !k{return nil,false}
  x.sourceExecutor=&sourceExecutorModuleOwner{self:x,w:w,atomic:atomic,complete:complete}
 }
 return x,sourceExecutorModuleKnown(x,w)
}
func sourceExecutorNextPathId(x *ExecutorT,w *sourceExecutorModuleWitness)(int32,bool){
 if !sourceExecutorModuleKnown(x,w){return 0,false};o:=x.sourceExecutor
 id,k:=w.incrementAndGet(o.atomic);if !k||id!=o.expected+1{return 0,false};o.expected=id;return id,true
}
func(x *ExecutorT)requireOrdinarySourceExecutor(){if x.sourceExecutor!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected executor native use held"})};x.sourceNativeExecutor=true}
