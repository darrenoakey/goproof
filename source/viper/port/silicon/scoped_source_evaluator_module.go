// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original evaluator singleton, inherited SymbolicExecutionRules
// debugOn lazy actual current config option, no eager getter.
package silicon
import "gobra-direct/viper/silver"
type sourceEvaluatorModuleWitness struct{
 self *sourceEvaluatorModuleWitness
 module func(*EvaluatorT)(first,known bool)
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
}
type sourceEvaluatorModuleOwner struct{self *EvaluatorT;base *SymbolicExecutionRulesBase;w *sourceEvaluatorModuleWitness;debugKnown bool;debug bool}
func sourceEvaluatorModuleKnown(x *EvaluatorT,w *sourceEvaluatorModuleWitness)bool{return x==Evaluator&&x.Self()==x&&w!=nil&&w.self==w&&w.module!=nil&&w.config!=nil&&w.debug!=nil&&x.sourceEvaluator!=nil&&x.sourceEvaluator.self==x&&x.sourceEvaluator.base==&x.SymbolicExecutionRulesBase&&x.sourceEvaluator.w==w&&!x.sourceNativeEvaluator}
func sourceEvaluatorModule(w *sourceEvaluatorModuleWitness)(*EvaluatorT,bool){
 if w==nil||w.self!=w||w.module==nil||w.config==nil||w.debug==nil{return nil,false}
 x:=Evaluator;first,k:=w.module(x);if !k{return nil,false};if first{if x.sourceEvaluator!=nil||x.sourceNativeEvaluator{return nil,false};x.sourceEvaluator=&sourceEvaluatorModuleOwner{self:x,base:&x.SymbolicExecutionRulesBase,w:w}}
 return x,sourceEvaluatorModuleKnown(x,w)
}
func sourceEvaluatorDebug(x *EvaluatorT,w *sourceEvaluatorModuleWitness)(bool,bool){
 if !sourceEvaluatorModuleKnown(x,w){return false,false};o:=x.sourceEvaluator
 return x.debugOn.GetQualified(func()(bool,bool){c,k:=w.config();if !k||c==nil{return false,false};d,k:=w.debug(c);if !k{return false,false};o.debugKnown=true;o.debug=d;return d,true},func(v bool)bool{return o.debugKnown&&o.debug==v})
}
func(x *EvaluatorT)requireOrdinarySourceEvaluator(){if x.sourceEvaluator!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected evaluator native use held"})};x.sourceNativeEvaluator=true}
