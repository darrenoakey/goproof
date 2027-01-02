// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected allProvers and per-pool pooledVerifiers modules and
// original source forwarding to concrete stock-Z3 receivers.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMainAggregateWitness struct{
 self *sourceMainAggregateWitness;main *DefaultMainVerifierImpl
 mainAccess func(*DefaultMainVerifierImpl)(first,known bool)
 poolAccess func(*DefaultVerificationPoolManager)(first,known bool)
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
 seqModule,emptyVarargs func()bool
}
func(w *sourceMainAggregateWitness)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&m!=nil&&w.mainAccess!=nil&&w.poolAccess!=nil&&w.config!=nil&&w.debug!=nil&&w.seqModule!=nil&&w.emptyVarargs!=nil}
type sourceAggregateOwner struct{
 self ProverLike;base *ProverLikeBase;main *DefaultMainVerifierImpl;pool *DefaultVerificationPoolManager;w *sourceMainAggregateWitness
 debug bool;assumptions sourcewriterlist.List[*DebugAxiom]
}
func sourceMainBindAggregates(m *DefaultMainVerifierImpl,w *sourceMainAggregateWitness)bool{
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||!w.known(m)||m.sourceMain.aggregate!=nil{return false};m.sourceMain.aggregate=w;return true
}
func sourceAggregateInitialize(o *sourceAggregateOwner)bool{
 if o==nil||!o.w.known(o.main)||o.base==nil||o.base.Self()!=o.self{return false}
 // Original inherited ProverLike eager actual global Config.debugMode,
 // then separate Seq() empty literal. Selected no-debug only.
 cfg,k:=o.w.config();if !k||cfg!=o.main.sourceMain.config{return false}
 debug,k:=o.w.debug(cfg);if !k||debug{return false};o.debug=debug
 if !o.w.seqModule()||!o.w.emptyVarargs(){return false};o.assumptions=sourcewriterlist.Nil[*DebugAxiom]()
 return true
}
func sourceMainAllProversModule(b *DefaultMainVerifierBase)(*DefaultAllProversT,bool){
 if !sourceMainVerifierKnown(b){return nil,false};m:=b.sourceMain.self;w:=m.sourceMain.aggregate;if !w.known(m){return nil,false}
 first,k:=w.mainAccess(m);if !k{return nil,false}
 return b.defaultAllProvers.GetQualified(func()(*DefaultAllProversT,bool){
  if !first{return nil,false};x:=&DefaultAllProversT{};x.InitSelf(x);x.mainVerifier=m
  o:=&sourceAggregateOwner{self:x,base:&x.ProverLikeBase,main:m,w:w}
  if !sourceAggregateInitialize(o){return nil,false};x.sourceAggregate=o;return x,sourceAggregateBaseKnown(o,&x.ProverLikeBase)
 },func(x *DefaultAllProversT)bool{return !first&&x!=nil&&sourceAggregateBaseKnown(x.sourceAggregate,&x.ProverLikeBase)&&x.sourceAggregate.main==m&&x.sourceAggregate.w==w})
}
func sourcePoolPooledVerifiersModule(b *VerificationPoolManagerBase)(*_pooledVerifiersT,bool){
 if b==nil||b.sourcePool==nil||b.sourcePool.base!=b||!sourceVerificationPoolKnown(b.sourcePool.self){return nil,false}
 pool:=b.sourcePool.self;m:=b.sourcePool.main;w:=m.sourceMain.aggregate;if !w.known(m){return nil,false}
 first,k:=w.poolAccess(pool);if !k{return nil,false}
 return b.pooledVerifiers_.GetQualified(func()(*_pooledVerifiersT,bool){
  if !first{return nil,false};x:=&_pooledVerifiersT{};x.InitSelf(x);x.poolManager=b
  o:=&sourceAggregateOwner{self:x,base:&x.ProverLikeBase,main:m,pool:pool,w:w}
  if !sourceAggregateInitialize(o){return nil,false};x.sourceAggregate=o;return x,sourceAggregateBaseKnown(o,&x.ProverLikeBase)
 },func(x *_pooledVerifiersT)bool{return !first&&x!=nil&&sourceAggregateBaseKnown(x.sourceAggregate,&x.ProverLikeBase)&&x.sourceAggregate.pool==pool&&x.sourceAggregate.w==w})
}
func sourceAggregateMarker(b *ProverLikeBase)*sourceAggregateOwner{
 if b==nil{return nil};switch x:=b.Self().(type){case *DefaultAllProversT:if x!=nil{return x.sourceAggregate};case *_pooledVerifiersT:if x!=nil{return x.sourceAggregate}};return nil
}
func sourceAggregateBaseKnown(o *sourceAggregateOwner,b *ProverLikeBase)bool{
 if o==nil||b==nil||o.base!=b||b.Self()!=o.self||!o.w.known(o.main)||!sourceMainVerifierKnown(&o.main.DefaultMainVerifierBase)||o.main.sourceMain.aggregate!=o.w||o.debug||!o.assumptions.Known()||!o.assumptions.IsEmpty(){return false}
 switch x:=o.self.(type){
 case *DefaultAllProversT:return x!=nil&&x.sourceAggregate==o&&&x.ProverLikeBase==b&&x.mainVerifier==o.main&&o.pool==nil
 case *_pooledVerifiersT:return x!=nil&&x.sourceAggregate==o&&&x.ProverLikeBase==b&&o.pool!=nil&&x.poolManager==&o.pool.VerificationPoolManagerBase&&sourceVerificationPoolKnown(o.pool)&&o.pool.sourcePool.main==o.main
 };return false
}
func sourceAggregateUnavailable(){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected source prover aggregate entry held"})}
func sourceAggregateWorkerProver(x *WorkerVerifierImpl)(*Z3ProverStdIOImpl,bool){
 if x==nil||!sourceWorkerVerifierKnown(&x.WorkerVerifierBase){return nil,false}
 p,k:=x.Decider().Prover().(*Z3ProverStdIOImpl);return p,k&&sourceZ3ProverKnown(p)
}
func sourceAggregateMainProver(o *sourceAggregateOwner)(*Z3ProverStdIOImpl,bool){
 p,k:=o.main.Decider().Prover().(*Z3ProverStdIOImpl);return p,k&&sourceZ3ProverKnown(p)
}
func sourceAggregatePooled(o *sourceAggregateOwner)(*sourceAggregateOwner,bool){
 manager,k:=o.main.VerificationPoolManager_().(*DefaultVerificationPoolManager);if !k{return nil,false}
 p,k:=manager.PooledVerifiers().(*_pooledVerifiersT);if !k||p==nil{return nil,false};return p.sourceAggregate,sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase)
}
func sourceAggregateInvoke(o *sourceAggregateOwner,f func(*Z3ProverStdIOImpl)bool)bool{
 if o==nil||!sourceAggregateBaseKnown(o,o.base)||f==nil{return false}
 if o.pool==nil{
  p,k:=sourceAggregateMainProver(o);if !k||!f(p){return false}
  pooled,k:=sourceAggregatePooled(o);return k&&sourceAggregateInvoke(pooled,f)
 }
 workers:=o.pool.sourcePool.workers;if !workers.Known(){return false}
 for i:=0;i<workers.Len();i++{worker:=workers.At(i);p,k:=sourceAggregateWorkerProver(worker);if !k||!f(p){return false}}
 return true
}
func sourceAggregateEmit(o *sourceAggregateOwner,text string)bool{return sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{w,k:=sourceZ3BoundOperations(p);return k&&sourceZ3ProverEmit(p,text,w)})}
func sourceAggregateEmitAll(o *sourceAggregateOwner,lines sourcewriterlist.List[string])bool{return lines.Known()&&sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{return sourceZ3BoundEmitAll(p,lines)})}
func sourceAggregateEmitSettings(o *sourceAggregateOwner,lines sourcewriterlist.List[string])bool{return lines.Known()&&sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{return sourceZ3BoundEmitSettings(p,lines)})}
func sourceAggregateAssume(o *sourceAggregateOwner,term Term)bool{return sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{w,k:=sourceZ3BoundOperations(p);return k&&sourceZ3ProverAssume(p,term,w)})}
func sourceAggregateDeclare(o *sourceAggregateOwner,decl Decl)bool{return sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{w,k:=sourceZ3BoundOperations(p);return k&&sourceZ3ProverDeclare(p,decl,w)})}
func sourceAggregateSaturateData(o *sourceAggregateOwner,data sourceoption.Option[*ProverStateSaturationTimeout])bool{return data.Known()&&sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{return sourceZ3BoundSaturate(p,data)})}
func sourceAggregateSaturateDirect(o *sourceAggregateOwner,timeout int32,comment string)bool{
 return sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{
  w,k:=sourceZ3BoundOperations(p);if !k{return false};run:=p.sourceStdIO.run
  // Original no-log by-name state saturation comment not forced.
  if !sourceZ3SetTimeout(run,sourceoption.Some(timeout),w)||!sourceZ3WriteLine(run,"(check-sat)",w){return false};_,k=sourceZ3ReadLine(run,w);return k
 })
}
func sourceAggregateComment(o *sourceAggregateOwner,content func()(string,bool))bool{
 if o==nil||!sourceAggregateBaseKnown(o,o.base)||content==nil{return false}
 // Original each aggregate has its own shared lazy comment value.
 var cell rt.Lazy[string];known:=false
 c:=func()(string,bool){return cell.GetQualified(func()(string,bool){v,k:=content();known=k;return v,k},func(string)bool{return known})}
 noLog:=func(p *Z3ProverStdIOImpl,byName func()(string,bool))bool{if byName==nil{return false};_,k:=sourceZ3BoundOperations(p);return k}
 if o.pool==nil{
  p,k:=sourceAggregateMainProver(o);if !k||!noLog(p,c){return false}
  pooled,k:=sourceAggregatePooled(o);return k&&sourceAggregateComment(pooled,c)
 }
 return sourceAggregateInvoke(o,func(p *Z3ProverStdIOImpl)bool{return noLog(p,c)})
}
type sourceAggregateStringValue struct{text string;retained scala21318treeseqmap.SourceTreeSeqKey}
func sourceAggregateSetOption(o *sourceAggregateOwner,name,value string)(sourceAggregateStringValue,bool){
 var no sourceAggregateStringValue
 if o==nil||!sourceAggregateBaseKnown(o,o.base){return no,false}
 set:=func(p *Z3ProverStdIOImpl)(sourceAggregateStringValue,bool){
  w,k:=sourceZ3BoundOperations(p);if !k{return no,false};text,retained,k:=sourceZ3ProverSetOption(p,name,value,w);return sourceAggregateStringValue{text,retained},k
 }
 if o.pool==nil{
  p,k:=sourceAggregateMainProver(o);if !k{return no,false};if _,k=set(p);!k{return no,false}
  pooled,k:=sourceAggregatePooled(o);if !k{return no,false};return sourceAggregateSetOption(pooled,name,value)
 }
 // Original complete strict Vector.map then head, not an early return.
 workers:=o.pool.sourcePool.workers;if !workers.Known()||workers.Len()==0{return no,false}
 mapped,k:=sourcewritervec.Map(workers,func(x *WorkerVerifierImpl)(sourceAggregateStringValue,bool){p,k:=sourceAggregateWorkerProver(x);if !k{return no,false};return set(p)})
 if !k||!mapped.Known()||mapped.Len()==0{return no,false};return mapped.At(0),true
}
