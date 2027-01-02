// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit spec analysisInfosPre/Postcondition,
// DefaultDecider.defaultAnalysisInfos and NoopAnalysisInfos.withJoinInfo.
package silicon
import "gobra-direct/viper/silver"
type sourceSpecificationAnalysisWitness struct{
 self *sourceSpecificationAnalysisWitness
 supporter *DefaultFunctionsSupporterT
 noop *sourceNoopAnalysisWitness
 join *silver.ScopedSourceSiliconEvalStackJoinWitness
}
func(w *sourceSpecificationAnalysisWitness)known(x *DefaultFunctionsSupporterT)bool{return w!=nil&&w.self==w&&w.supporter==x&&sourceFunctionsSupporterKnown(x)&&w.noop.known()&&w.join!=nil}
func sourceDefaultDeciderAnalysisInfos(d *DefaultDeciderT,w *sourceNoopAnalysisWitness)(*NoopAnalysisInfosT,bool){
 if !sourceDefaultDeciderKnown(d)||!w.known(){return nil,false}
 // Actual DefaultDecider getter body is direct NoopAnalysisInfos
 // module; no extra AnalysisInfos.default companion demand.
 return sourceNoopAnalysisModule(w)
}
func sourceSpecificationJoin(x *DefaultFunctionsSupporterT,pre bool,w *sourceSpecificationAnalysisWitness)(*NoopAnalysisInfosT,bool){
 if !w.known(x){return nil,false}
 // Original v.decider then defaultAnalysisInfos receiver before
 // independent EvalStackDependencyAnalysisJoin arguments.
 d,k:=sourceFunctionVerifyDecider(x);if !k{return nil,false}
 actual,k:=sourceDefaultDeciderAnalysisInfos(d,w.noop);if !k{return nil,false}
 join,k:=silver.ScopedSourceSiliconEvalStackJoin(pre,w.join);if !k||!silver.ScopedSourceSiliconEvalStackJoinKnown(join){return nil,false}
 result,k:=actual.WithJoinInfo(join).(*NoopAnalysisInfosT)
 return result,k&&result==actual&&sourceNoopAnalysisKnown(result,w.noop)
}
