// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected MethodSupporter/CfgSupporter per-worker modules.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceWorkerSupporterWitness struct{
 self *sourceWorkerSupporterWitness;worker WorkerVerifier
 methodModule,cfgModule func(WorkerVerifier)(first,known bool)
 seqEmpty func()bool
 method *DefaultMethodSupporterT;cfg *CfgSupporterT
}
func(w *sourceWorkerSupporterWitness)known(v WorkerVerifier)bool{return w!=nil&&w.self==w&&v!=nil&&w.worker==v&&w.methodModule!=nil&&w.cfgModule!=nil&&w.seqEmpty!=nil}
type sourceMethodSupporterOwner struct{self *DefaultMethodSupporterT;base *MethodSupporterBase;w *sourceWorkerSupporterWitness;units sourcewriterlist.List[*silver.Method]}
type sourceCfgSupporterOwner struct{self *CfgSupporterT;w *sourceWorkerSupporterWitness;units sourcewriterlist.List[*silver.SilverCfg]}
func sourceWorkerMethodSupporter(v WorkerVerifier,w *sourceWorkerSupporterWitness)(*DefaultMethodSupporterT,bool){
 if !w.known(v){return nil,false};first,k:=w.methodModule(v);if !k{return nil,false}
 if first{
  if w.method!=nil{return nil,false};x:=&DefaultMethodSupporterT{};b:=&x.MethodSupporterBase;b.InitSelf(x);b.verifier=v
  // Original _units is null until analyze; no invented Nil.
  b.sourceMethod=&sourceMethodSupporterOwner{self:x,base:b,w:w};w.method=x
 }
 return w.method,sourceMethodSupporterKnown(w.method)
}
func sourceMethodSupporterKnown(x *DefaultMethodSupporterT)bool{
 if x==nil||x.Self()!=x||x.sourceMethod==nil{return false};o:=x.sourceMethod
 return o.self==x&&o.base==&x.MethodSupporterBase&&o.w!=nil&&o.w.known(o.w.worker)&&o.w.method==x&&x.verifier==o.w.worker&&x.units_==nil
}
func sourceMethodSupporterAnalyze(b *MethodSupporterBase,p *silver.Program)bool{
 if b==nil||b.sourceMethod==nil||b.sourceMethod.base!=b||!sourceMethodSupporterKnown(b.sourceMethod.self){return false}
 f,k:=silver.ScopedSourceProgramFieldsOf(p);if !k{return false};b.sourceMethod.units=f.Methods;return true
}
func sourceMethodSupporterUnits(x *DefaultMethodSupporterT)(sourcewriterlist.List[*silver.Method],bool){
 if !sourceMethodSupporterKnown(x)||!x.sourceMethod.units.Known(){return sourcewriterlist.List[*silver.Method]{},false};return x.sourceMethod.units,true
}
func(b *MethodSupporterBase)requireOrdinarySourceMethodSupporter(){if b.sourceMethod!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MethodSupporter native entry held"})}}
func sourceWorkerCfgSupporter(v WorkerVerifier,w *sourceWorkerSupporterWitness)(*CfgSupporterT,bool){
 if !w.known(v){return nil,false};first,k:=w.cfgModule(v);if !k{return nil,false}
 if first{
  if w.cfg!=nil{return nil,false};x:=&CfgSupporterT{verifier:v};x.InitSelf(x)
  // Original _units is null until reset.
  x.sourceCfg=&sourceCfgSupporterOwner{self:x,w:w};w.cfg=x
 }
 return w.cfg,sourceCfgSupporterKnown(w.cfg)
}
func sourceCfgSupporterKnown(x *CfgSupporterT)bool{
 if x==nil||x.Self()!=x||x.sourceCfg==nil{return false};o:=x.sourceCfg
 return o.self==x&&o.w!=nil&&o.w.known(o.w.worker)&&o.w.cfg==x&&x.verifier==o.w.worker&&x.units_==nil
}
func sourceCfgSupporterReset(x *CfgSupporterT)bool{
 if !sourceCfgSupporterKnown(x)||!x.sourceCfg.w.seqEmpty(){return false};x.sourceCfg.units=sourcewriterlist.Nil[*silver.SilverCfg]();return true
}
func(x *CfgSupporterT)requireOrdinarySourceCfgSupporter(){if x.sourceCfg!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected CfgSupporter native entry held"})}}
