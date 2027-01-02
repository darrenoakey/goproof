// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original producer singleton inherited symbolic debugOn Lazy.
package silicon
import "gobra-direct/viper/silver"
type sourceProducerModuleWitness struct{
 self *sourceProducerModuleWitness
 module func(*ProducerT)(first,known bool)
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
}
type sourceProducerModuleOwner struct{self *ProducerT;base *SymbolicExecutionRulesBase;w *sourceProducerModuleWitness;debugKnown,debug bool}
func sourceProducerModuleKnown(x *ProducerT,w *sourceProducerModuleWitness)bool{return x==Producer&&x.Self()==x&&w!=nil&&w.self==w&&w.module!=nil&&w.config!=nil&&w.debug!=nil&&x.sourceProducer!=nil&&x.sourceProducer.self==x&&x.sourceProducer.base==&x.SymbolicExecutionRulesBase&&x.sourceProducer.w==w&&!x.sourceNativeProducer}
func sourceProducerModule(w *sourceProducerModuleWitness)(*ProducerT,bool){
 if w==nil||w.self!=w||w.module==nil||w.config==nil||w.debug==nil{return nil,false}
 x:=Producer;first,k:=w.module(x);if !k{return nil,false}
 if first{if x.sourceProducer!=nil||x.sourceNativeProducer{return nil,false};x.sourceProducer=&sourceProducerModuleOwner{self:x,base:&x.SymbolicExecutionRulesBase,w:w}}
 return x,sourceProducerModuleKnown(x,w)
}
func sourceProducerDebug(x *ProducerT,w *sourceProducerModuleWitness)(bool,bool){
 if !sourceProducerModuleKnown(x,w){return false,false};o:=x.sourceProducer
 return x.debugOn.GetQualified(func()(bool,bool){cfg,k:=w.config();if !k||cfg==nil{return false,false};d,k:=w.debug(cfg);if !k{return false,false};o.debugKnown=true;o.debug=d;return d,true},func(v bool)bool{return o.debugKnown&&o.debug==v})
}
func(x *ProducerT)requireOrdinarySourceProducer(){if x.sourceProducer!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected producer native use held"})};x.sourceNativeProducer=true}
