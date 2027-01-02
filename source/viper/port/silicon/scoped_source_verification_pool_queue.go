// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// VerificationPoolManager.scala135–142,181–193 selected normal submit.
// Actual JVM thread/pool/task/future identity witnesses remain unbound.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"

type sourceWorkerPoolTask struct{
 self *sourceWorkerPoolTask
 pool *DefaultVerificationPoolManager
 effects *sourceWorkerPoolQueueWitness
 task func(*WorkerVerifierImpl)(sourcewriterlist.List[VerificationResult],bool)
}
type sourceWorkerPoolFuture struct{
 self *sourceWorkerPoolFuture
 task *sourceWorkerPoolTask
 actual any
}
type sourceWorkerPoolQueueWitness struct{
 self *sourceWorkerPoolQueueWitness
 pool *DefaultVerificationPoolManager
 currentThread func()(any,bool)
 isWorker func(any)(bool,bool)
 worker func(any)(*WorkerVerifierImpl,bool)
 class func()bool
 submit func(any,*sourceWorkerPoolTask)(any,bool)
 sameTask func(any,*sourceWorkerPoolTask)(bool,bool)
 get func(any)(sourcewriterlist.List[VerificationResult],bool)
}
func(w *sourceWorkerPoolQueueWitness)known(p *DefaultVerificationPoolManager)bool{
 return w!=nil&&w.self==w&&w.pool==p&&sourceVerificationPoolKnown(p)&&p.sourcePool.started&&!p.sourcePool.stopped&&w.currentThread!=nil&&w.isWorker!=nil&&w.worker!=nil&&w.class!=nil&&w.submit!=nil&&w.sameTask!=nil&&w.get!=nil
}
func(t *sourceWorkerPoolTask)compute()(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if t==nil||t.self!=t||!t.effects.known(t.pool)||t.task==nil{return no,false}
 w:=t.effects
 // Original independent Thread.currentThread, actual cast then
 // retained worker getter. No host goroutine mapping guessed.
 thread,k:=w.currentThread();if !k||thread==nil{return no,false}
 isWorker,k:=w.isWorker(thread);if !k||!isWorker{return no,false}
 worker,k:=w.worker(thread);if !k||worker==nil||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase)||worker.sourceWorker.main!=t.pool.sourcePool.main{return no,false}
 // Selected worker must be one of actual retained pool owners.
 workers:=t.pool.sourcePool.workers;found:=false
 for i:=0;i<workers.Len();i++{if workers.At(i)==worker{found=true;break}}
 if !found{return no,false}
 result,k:=t.task(worker);return result,k&&result.Known()
}
func sourceWorkerPoolQueue(p *DefaultVerificationPoolManager,task func(*WorkerVerifierImpl)(sourcewriterlist.List[VerificationResult],bool),w *sourceWorkerPoolQueueWitness)(*sourceWorkerPoolFuture,bool){
 if !w.known(p)||task==nil{return nil,false}
 thread,k:=w.currentThread();if !k||thread==nil{return nil,false}
 worker,k:=w.isWorker(thread);if !k||worker{return nil,false} // original nested fork path held
 // Original threadPool receiver before fresh WorkerAwareForkJoinTask.
 executor:=p.sourcePool.threadPool
 if executor==nil||!w.class(){return nil,false}
 t:=&sourceWorkerPoolTask{pool:p,effects:w,task:task};t.self=t
 actual,k:=w.submit(executor,t);if !k||actual==nil{return nil,false}
 same,k:=w.sameTask(actual,t);if !k||!same{return nil,false}
 out:=&sourceWorkerPoolFuture{task:t,actual:actual};out.self=out;return out,true
}
func(f *sourceWorkerPoolFuture)get()(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if f==nil||f.self!=f||f.task==nil||f.task.self!=f.task||!f.task.effects.known(f.task.pool)||f.actual==nil{return no,false}
 w:=f.task.effects;same,k:=w.sameTask(f.actual,f.task);if !k||!same{return no,false}
 result,k:=w.get(f.actual);return result,k&&result.Known()
}
