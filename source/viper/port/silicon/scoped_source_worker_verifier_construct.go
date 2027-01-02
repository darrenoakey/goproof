// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected WorkerVerifier new expression and retained per-worker
// BaseVerifier, method and CFG modules.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceWorkerVerifierNewEffects struct{
 self *sourceWorkerVerifierNewEffects
 class func()bool
 config func()(*Config,bool)
 base func(*WorkerVerifierImpl)(*sourceBaseVerifierWitness,bool)
 supporters func(*WorkerVerifierImpl)(*sourceWorkerSupporterWitness,bool)
 listModule func()bool
 varargs func([2]silver.StatefulComponent)bool
}
func(w *sourceWorkerVerifierNewEffects)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.config!=nil&&w.base!=nil&&w.supporters!=nil&&w.listModule!=nil&&w.varargs!=nil}
type sourceWorkerVerifierNewToken struct{self *sourceWorkerVerifierNewToken;w *sourceWorkerVerifierNewEffects;used bool}
func sourceWorkerVerifierNewDemand(w *sourceWorkerVerifierNewEffects)(*sourceWorkerVerifierNewToken,bool){
 if !w.known()||!w.class(){return nil,false};t:=&sourceWorkerVerifierNewToken{w:w};t.self=t;return t,true
}
type sourceWorkerVerifierOwner struct{
 self *WorkerVerifierImpl;base *WorkerVerifierBase;w *sourceWorkerVerifierNewEffects
 main *DefaultMainVerifierImpl;id string;reporter silver.Reporter;debug bool
 supporters *sourceWorkerSupporterWitness
 method *DefaultMethodSupporterT;cfg *CfgSupporterT
 components sourcewriterlist.List[silver.StatefulComponent]
 ready bool
}
func sourceWorkerVerifierConstruct(t *sourceWorkerVerifierNewToken,main *DefaultMainVerifierImpl,id string,reporter silver.Reporter,debug bool)(*WorkerVerifierImpl,bool){
 if t==nil||t.self!=t||t.used||!t.w.known()||main==nil||!sourceMainVerifierKnown(&main.DefaultMainVerifierBase)||debug!=main.sourceMain.debug{return nil,false};t.used=true
 w:=t.w;x:=&WorkerVerifierImpl{};x.InitSelf(x);b:=&x.WorkerVerifierBase
 o:=&sourceWorkerVerifierOwner{self:x,base:b,w:w,main:main,id:id,reporter:reporter,debug:debug};b.sourceWorker=o;b.mainVerifier=main;b.reporter=reporter;b.debugMode=debug
 // Original superclass actual Verifier.config argument before id.
 config,k:=w.config();if !k||config!=main.sourceMain.config{return nil,false}
 bw,k:=w.base(x);if !k||bw==nil||bw==main.sourceBase.w||!sourceBaseVerifierConstruct(&b.BaseVerifierBase,x,config,id,bw){return nil,false}
 sw,k:=w.supporters(x);if !k||!sw.known(x)||sw.method!=nil||sw.cfg!=nil{return nil,false};o.supporters=sw
 // Original eager List module before actual methodSupporter and
 // cfgSupporter virtual module getter arguments.
 if !w.listModule(){return nil,false}
 method,k:=x.MethodSupporter().(*DefaultMethodSupporterT);if !k||method!=o.method{return nil,false}
 cfg:=x.CfgSupporter();if cfg!=o.cfg{return nil,false}
 args:=[2]silver.StatefulComponent{method,cfg};if !w.varargs(args){return nil,false}
 i:=0;o.components,k=sourcewriterlist.FromIteratorQualified(func()(silver.StatefulComponent,bool,bool){if i==2{return nil,false,true};v:=args[i];i++;return v,true,true});if !k{return nil,false}
 o.ready=true;return x,sourceWorkerVerifierKnown(b)
}
func sourceWorkerVerifierPrimaryKnown(b *WorkerVerifierBase)bool{
 if b==nil||b.sourceWorker==nil{return false};o:=b.sourceWorker
 if o.self==nil||o.base!=b||&o.self.WorkerVerifierBase!=b||b.Self()!=o.self||!o.w.known()||o.main==nil||o.main!=b.mainVerifier||!sourceMainVerifierKnown(&o.main.DefaultMainVerifierBase)||o.debug!=b.debugMode{return false}
 mw:=o.main.sourceMain.w
 same,k:=mw.reporterSame(o.reporter,b.reporter);if !k||!same{return false};same,k=mw.reporterSame(o.reporter,o.main.sourceMain.reporter);return k&&same
}
func sourceWorkerVerifierMethod(b *WorkerVerifierBase)(*DefaultMethodSupporterT,bool){
 if !sourceWorkerVerifierPrimaryKnown(b)||!sourceBaseVerifierKnown(&b.BaseVerifierBase){return nil,false};o:=b.sourceWorker
 x,k:=sourceWorkerMethodSupporter(o.self,o.supporters);if !k||o.method!=nil&&o.method!=x{return nil,false};o.method=x;return x,true
}
func sourceWorkerVerifierCfg(b *WorkerVerifierBase)(*CfgSupporterT,bool){
 if !sourceWorkerVerifierPrimaryKnown(b)||!sourceBaseVerifierKnown(&b.BaseVerifierBase){return nil,false};o:=b.sourceWorker
 x,k:=sourceWorkerCfgSupporter(o.self,o.supporters);if !k||o.cfg!=nil&&o.cfg!=x{return nil,false};o.cfg=x;return x,true
}
func sourceWorkerVerifierKnown(b *WorkerVerifierBase)bool{
 if !sourceWorkerVerifierPrimaryKnown(b){return false};o:=b.sourceWorker
 return o.ready&&sourceBaseVerifierKnown(&b.BaseVerifierBase)&&b.uniqueId==o.id&&o.supporters.known(o.self)&&sourceMethodSupporterKnown(o.method)&&sourceCfgSupporterKnown(o.cfg)&&o.components.Known()
}
func(b *WorkerVerifierBase)requireSourceWorkerPrimaryIfMarked(){if b.sourceWorker!=nil&&!sourceWorkerVerifierPrimaryKnown(b){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WorkerVerifier primary fields held"})}}
func(b *WorkerVerifierBase)requireOrdinarySourceWorker(){if b.sourceWorker!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WorkerVerifier native entry held"})}}
func sourceWorkerVerifierLifecycle(b *WorkerVerifierBase,op string)bool{
 if !sourceWorkerVerifierKnown(b)||!sourceBaseVerifierLifecycle(&b.BaseVerifierBase,op){return false}
 these:=b.sourceWorker.components
 for !these.IsEmpty(){c:=sourcewriterlist.Head(these);switch op{case "Start":c.Start();case "Stop":c.Stop();default:return false};these=sourcewriterlist.DropOne(these)}
 return true
}
type sourceMainWorkerWitness struct{self *sourceMainWorkerWitness;main *DefaultMainVerifierImpl;newWorker *sourceWorkerVerifierNewEffects;formatID func(int32)(string,bool)}
func(w *sourceMainWorkerWitness)known(m *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&w.main==m&&w.newWorker.known()&&w.formatID!=nil}
func sourceMainBindWorker(m *DefaultMainVerifierImpl,w *sourceMainWorkerWitness)bool{
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||!w.known(m)||m.sourceMain.workers!=nil{return false};m.sourceMain.workers=w;return true
}
func sourceMainNextVerifierID(b *DefaultMainVerifierBase)(string,bool){
 if !sourceMainVerifierKnown(b){return "",false};o:=b.sourceMain;if !o.workers.known(o.self){return "",false}
 n,k:=sourceCounterNext(o.counter);if !k{return "",false}
 // Original f-interpolation %02d exact actual Formatter witness.
 return o.workers.formatID(n)
}
func sourceMainCreateWorker(b *DefaultMainVerifierBase)(*WorkerVerifierImpl,bool){
 if !sourceMainVerifierKnown(b){return nil,false};o:=b.sourceMain;if !o.workers.known(o.self){return nil,false}
 token,k:=sourceWorkerVerifierNewDemand(o.workers.newWorker);if !k{return nil,false}
 // Actual class before ordered this, nextUniqueVerifierId, reporter,
 // debugMode and then original WorkerVerifier constructor.
 self:=o.self;id:=self.NextUniqueVerifierId();reporter:=self.Reporter();debug:=self.DebugMode()
 return sourceWorkerVerifierConstruct(token,self,id,reporter,debug)
}
