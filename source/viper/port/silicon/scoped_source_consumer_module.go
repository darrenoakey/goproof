// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original consumer singleton inherited symbolic debugOn Lazy.
package silicon
import "gobra-direct/viper/silver"
type sourceConsumerModuleWitness struct{self *sourceConsumerModuleWitness;module func(*ConsumerT)(first,known bool);config func()(*Config,bool);debug func(*Config)(bool,bool)}
type sourceConsumerModuleOwner struct{self *ConsumerT;base *SymbolicExecutionRulesBase;w *sourceConsumerModuleWitness;debugKnown,debug bool}
func sourceConsumerModuleKnown(x *ConsumerT,w *sourceConsumerModuleWitness)bool{return x==Consumer&&x.Self()==x&&w!=nil&&w.self==w&&w.module!=nil&&w.config!=nil&&w.debug!=nil&&x.sourceConsumer!=nil&&x.sourceConsumer.self==x&&x.sourceConsumer.base==&x.SymbolicExecutionRulesBase&&x.sourceConsumer.w==w&&!x.sourceNativeConsumer}
func sourceConsumerModule(w *sourceConsumerModuleWitness)(*ConsumerT,bool){
 if w==nil||w.self!=w||w.module==nil||w.config==nil||w.debug==nil{return nil,false}
 x:=Consumer;first,k:=w.module(x);if !k{return nil,false}
 if first{if x.sourceConsumer!=nil||x.sourceNativeConsumer{return nil,false};x.sourceConsumer=&sourceConsumerModuleOwner{self:x,base:&x.SymbolicExecutionRulesBase,w:w}}
 return x,sourceConsumerModuleKnown(x,w)
}
func sourceConsumerDebug(x *ConsumerT,w *sourceConsumerModuleWitness)(bool,bool){
 if !sourceConsumerModuleKnown(x,w){return false,false};o:=x.sourceConsumer
 return x.debugOn.GetQualified(func()(bool,bool){cfg,k:=w.config();if !k||cfg==nil{return false,false};d,k:=w.debug(cfg);if !k{return false,false};o.debugKnown=true;o.debug=d;return d,true},func(v bool)bool{return o.debugKnown&&o.debug==v})
}
func(x *ConsumerT)requireOrdinarySourceConsumer(){if x.sourceConsumer!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected consumer native use held"})};x.sourceNativeConsumer=true}
