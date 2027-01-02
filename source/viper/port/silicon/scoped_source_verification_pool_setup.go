// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected VerificationPoolManager constructor and normal
// first fitting worker pool setup; actual Java/Commons provider held.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewritervec")
type sourceVerificationPoolNewEffects struct{
 self *sourceVerificationPoolNewEffects;main *DefaultMainVerifierImpl
 class func(string)bool
 config func()(*Config,bool);number func(*Config)(int32,bool)
 start *sourceVerificationPoolStartEffects
}
func(w *sourceVerificationPoolNewEffects)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&m!=nil&&w.class!=nil&&w.config!=nil&&w.number!=nil&&w.start.known(w)}
type sourceVerificationPoolNewToken struct{self *sourceVerificationPoolNewToken;w *sourceVerificationPoolNewEffects;used bool}
func sourceVerificationPoolNewDemand(w *sourceVerificationPoolNewEffects,m *DefaultMainVerifierImpl)(*sourceVerificationPoolNewToken,bool){
 if !w.known(m)||!w.class("DefaultVerificationPoolManager"){return nil,false};t:=&sourceVerificationPoolNewToken{w:w};t.self=t;return t,true
}
type sourceVerificationPoolOwner struct{
 self *DefaultVerificationPoolManager;base *VerificationPoolManagerBase;main *DefaultMainVerifierImpl;w *sourceVerificationPoolNewEffects
 count int32
 workers sourcewritervec.SourceWriterEffectVector[*WorkerVerifierImpl]
 config,factory,synchronizedFactory,pool,threadFactory,threadPool any
 started,adding,stopped bool
 pending *WorkerVerifierImpl
 stop *sourceVerificationPoolStopEffects
}
type sourceVerificationPoolStartEffects struct{
 self *sourceVerificationPoolStartEffects
 parent *sourceVerificationPoolNewEffects
 vectorEmpty, poolUtilsClass func()bool
 newConfig func()(any,bool)
 setMaxTotal,setMaxIdle func(any,int32)bool
 setBlockWhenExhausted func(any,bool)bool
 factoryModule func(*DefaultVerificationPoolManager,func()(*WorkerVerifierImpl,bool),func(*WorkerVerifierImpl)(any,bool))(any,bool)
 wrapWorker func(*WorkerVerifierImpl)(any,bool)
 synchronizeFactory func(any)(any,bool)
 newObjectPool func(any,any)(any,bool)
 maxTotal func(any)(int32,bool)
 addObjects func(any,int32)bool
 newThreadFactory func(*DefaultVerificationPoolManager)(any,bool)
 newThreadPool func(int32,any,any,bool)(any,bool)
 knownOpaque func(any)bool
}
func(w *sourceVerificationPoolStartEffects)known(parent *sourceVerificationPoolNewEffects)bool{
 return w!=nil&&w.self==w&&w.parent==parent&&w.vectorEmpty!=nil&&w.poolUtilsClass!=nil&&w.newConfig!=nil&&w.setMaxTotal!=nil&&w.setMaxIdle!=nil&&w.setBlockWhenExhausted!=nil&&w.factoryModule!=nil&&w.wrapWorker!=nil&&w.synchronizeFactory!=nil&&w.newObjectPool!=nil&&w.maxTotal!=nil&&w.addObjects!=nil&&w.newThreadFactory!=nil&&w.newThreadPool!=nil&&w.knownOpaque!=nil
}
func sourceVerificationPoolConstruct(t *sourceVerificationPoolNewToken,m *DefaultMainVerifierImpl)(*DefaultVerificationPoolManager,bool){
 if t==nil||t.self!=t||t.used||!t.w.known(m)||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase){return nil,false};t.used=true;w:=t.w
 x:=&DefaultVerificationPoolManager{};x.InitSelf(x);b:=&x.VerificationPoolManagerBase;b.mainVerifier=m
 c,k:=w.config();if !k||c!=m.sourceMain.config{return nil,false}
 n,k:=w.number(c);if !k{return nil,false};b.numberOfWorkers=int(n)
 b.sourcePool=&sourceVerificationPoolOwner{self:x,base:b,main:m,w:w,count:n}
 // Original workerVerifiers, threadPool, workerVerifierPool null.
 // Both nested modules and actual pool state unforced.
 return x,sourceVerificationPoolKnown(x)
}
func sourceVerificationPoolKnown(x *DefaultVerificationPoolManager)bool{
 if x==nil||x.Self()!=x||x.sourcePool==nil{return false};o:=x.sourcePool;b:=&x.VerificationPoolManagerBase
 if o.self!=x||o.base!=b||o.main==nil||o.main!=b.mainVerifier||!o.w.known(o.main)||!sourceMainVerifierKnown(&o.main.DefaultMainVerifierBase)||int(o.count)!=b.numberOfWorkers||b.workerVerifiers!=nil||b.threadPool!=nil||b.workerVerifierPool!=nil{return false}
 if !o.started{return true}
 w:=o.w.start;return o.workers.Known()&&o.workers.Len()==int(o.count)&&w.knownOpaque(o.config)&&w.knownOpaque(o.factory)&&w.knownOpaque(o.synchronizedFactory)&&w.knownOpaque(o.pool)&&w.knownOpaque(o.threadFactory)&&w.knownOpaque(o.threadPool)
}
func sourceMainBindVerificationPool(m *DefaultMainVerifierImpl,w *sourceVerificationPoolNewEffects)bool{
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||!w.known(m)||m.sourceMain.poolNew!=nil{return false};m.sourceMain.poolNew=w;return true
}
func sourceMainVerificationPool(b *DefaultMainVerifierBase)(*DefaultVerificationPoolManager,bool){
 if !sourceMainVerifierKnown(b){return nil,false};o:=b.sourceMain;if !o.poolNew.known(o.self){return nil,false}
 p,k:=b.verificationPoolManager_.GetQualified(func()(VerificationPoolManager,bool){t,k:=sourceVerificationPoolNewDemand(o.poolNew,o.self);if !k{return nil,false};return sourceVerificationPoolConstruct(t,o.self)},func(v VerificationPoolManager)bool{x,k:=v.(*DefaultVerificationPoolManager);return k&&sourceVerificationPoolKnown(x)&&x.sourcePool.main==o.self&&x.sourcePool.w==o.poolNew})
 if !k{return nil,false};x,k:=p.(*DefaultVerificationPoolManager);return x,k&&sourceVerificationPoolKnown(x)
}
func sourceVerificationPoolStart(x *DefaultVerificationPoolManager)bool{
 if !sourceVerificationPoolKnown(x){return false};o:=x.sourcePool;w:=o.w.start
 // First selected bounded fitting-vector successful setup only.
 if o.started||o.workers.Known()||o.count<=0||o.count>32{return false}
 if !w.vectorEmpty(){return false};o.workers=sourcewritervec.EmptySourceVector[*WorkerVerifierImpl]()
 if !o.w.class("GenericObjectPoolConfig"){return false}
 var k bool;o.config,k=w.newConfig();if !k||!w.knownOpaque(o.config){return false}
 if !w.setMaxTotal(o.config,o.count)||!w.setMaxIdle(o.config,o.count)||!w.setBlockWhenExhausted(o.config,true){return false}
 if !w.poolUtilsClass(){return false}
 // Original workerVerifierPoolableObjectFactory nested module,
 // actual deferred create and wrap methods, no eager worker creation.
 create:=func()(*WorkerVerifierImpl,bool){
  if !o.adding||o.started||o.pending!=nil||!o.workers.Known()||o.workers.Len()>=int(o.count){return nil,false}
  actual,k:=x.CreateWorker().(*WorkerVerifierImpl);if !k||!sourceWorkerVerifierKnown(&actual.WorkerVerifierBase)||actual.sourceWorker.main!=o.main{return nil,false}
  next,k:=sourcewritervec.PrependOne(o.workers,actual);if !k{return nil,false};o.workers=next;o.pending=actual;return actual,true
 }
 wrap:=func(worker *WorkerVerifierImpl)(any,bool){
  if !o.adding||o.started||worker==nil||o.pending!=worker||!o.w.class("DefaultPooledObject")||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase){return nil,false}
  p,k:=w.wrapWorker(worker);if !k||!w.knownOpaque(p){return nil,false};o.pending=nil;return p,true
 }
 o.factory,k=w.factoryModule(x,create,wrap);if !k||!w.knownOpaque(o.factory){return false}
 o.synchronizedFactory,k=w.synchronizeFactory(o.factory);if !k||!w.knownOpaque(o.synchronizedFactory){return false}
 if !o.w.class("GenericObjectPool"){return false};o.pool,k=w.newObjectPool(o.synchronizedFactory,o.config);if !k||!w.knownOpaque(o.pool){return false}
 max,k:=w.maxTotal(o.config);if !k||max!=o.count{return false};o.adding=true;added:=w.addObjects(o.pool,max);o.adding=false;if !added||o.pending!=nil{return false}
 // Original assert workerVerifiers.length then independent getMaxTotal.
 length:=o.workers.Len();max,k=w.maxTotal(o.config);if !k||int(max)!=length{return false}
 // Original fitting Vector foreach order.
 workers:=o.workers;for i:=0;i<workers.Len();i++{worker:=workers.At(i);if worker==nil||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase)||!sourceWorkerVerifierLifecycle(&worker.WorkerVerifierBase,"Start"){return false}}
 // New ForkJoinPool class before actual maxTotal and independently
 // new WorkerBorrowingForkJoinThreadFactory, null, false arguments.
 if !o.w.class("ForkJoinPool"){return false};max,k=w.maxTotal(o.config);if !k||max!=o.count{return false}
 if !o.w.class("WorkerBorrowingForkJoinThreadFactory"){return false};o.threadFactory,k=w.newThreadFactory(x);if !k||!w.knownOpaque(o.threadFactory){return false}
 o.threadPool,k=w.newThreadPool(max,o.threadFactory,nil,false);if !k||!w.knownOpaque(o.threadPool){return false}
 o.started=true;return sourceVerificationPoolKnown(x)
}
func(b *VerificationPoolManagerBase)requireOrdinarySourcePool(){if b.sourcePool!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected VerificationPoolManager native entry held"})}}
