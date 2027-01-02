// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala281–284 body verification analysis,
// selected original disabled-dependency-analysis receivers.
package silicon
import "gobra-direct/viper/silver"
type sourceFunctionBodyAnalysisWitness struct{
 self *sourceFunctionBodyAnalysisWitness
 supporter *DefaultFunctionsSupporterT
 noop *sourceNoopAnalysisWitness
 strings *silver.ScopedSourceSiliconStringInfoWitness
 origin *silver.ScopedSourceSiliconOriginWitness
 evalJoin *silver.ScopedSourceSiliconEvalStackJoinWitness
 hooks *sourceNoAnalysisHooksWitness
 expInfo *silver.ScopedSourceSiliconExpInfoWitness
 simpleJoin *silver.ScopedSourceSiliconJoinWitness
}
func(w *sourceFunctionBodyAnalysisWitness)known(x *DefaultFunctionsSupporterT)bool{return w!=nil&&w.self==w&&w.supporter==x&&sourceFunctionsSupporterKnown(x)&&w.noop.known()&&w.strings!=nil&&w.origin!=nil&&w.evalJoin!=nil&&w.hooks!=nil&&w.expInfo!=nil&&w.simpleJoin!=nil}
func sourceFunctionBodyAnalysis(x *DefaultFunctionsSupporterT,body silver.Exp,w *sourceFunctionBodyAnalysisWitness)(*NoopAnalysisInfosT,*NoopAnalysisInfosT,*NoopAnalysisInfosT,bool){
 if !w.known(x)||!sourceEvaluatorSimpleExpressionKnown(body){return nil,nil,nil,false}
 // Original defaultAnalysisInfos receiver before explicit named
 // precondition source info and independent OriginType.Internal.
 d,k:=sourceFunctionVerifyDecider(x);if !k{return nil,nil,nil,false}
 n,k:=sourceDefaultDeciderAnalysisInfos(d,w.noop);if !k{return nil,nil,nil,false}
 info,k:=silver.ScopedSourceSiliconNewStringDependencyInfo("preconditions",w.strings);if !k{return nil,nil,nil,false}
 origin,k:=silver.ScopedSourceSiliconOriginInternal(w.origin);if !k{return nil,nil,nil,false}
 pre,k:=n.WithInfo2(info,origin).(*NoopAnalysisInfosT);if !k||pre!=n{return nil,nil,nil,false}
 // Independent defaultAnalysisInfos then actual Source/Down eval join.
 d,k=sourceFunctionVerifyDecider(x);if !k{return nil,nil,nil,false}
 n,k=sourceDefaultDeciderAnalysisInfos(d,w.noop);if !k{return nil,nil,nil,false}
 eval,k:=silver.ScopedSourceSiliconEvalStackJoin(false,w.evalJoin);if !k{return nil,nil,nil,false}
 post,k:=n.WithJoinInfo(eval).(*NoopAnalysisInfosT);if !k||post!=n{return nil,nil,nil,false}
 // Original analysisHooks receiver before independent v.decider
 // defaultAnalysisInfos argument, body.info then actual body.
 d,k=sourceFunctionVerifyDecider(x);if !k{return nil,nil,nil,false}
 h,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,nil,nil,false}
 d,k=sourceFunctionVerifyDecider(x);if !k{return nil,nil,nil,false}
 n,k=sourceDefaultDeciderAnalysisInfos(d,w.noop);if !k{return nil,nil,nil,false}
 entered,k:=sourceNoAnalysisEnterNode(h,n,body.Info(),body,w.hooks);if !k||entered!=n{return nil,nil,nil,false}
 join,k:=silver.ScopedSourceSiliconNewSourceDownJoin(func()(silver.DependencyAnalysisSourceInfo,bool){
  return silver.ScopedSourceSiliconCreateAnalysisExpInfo(func()(silver.Exp,bool){return body,true},w.expInfo)
 },w.simpleJoin);if !k{return nil,nil,nil,false}
 result,k:=entered.WithJoinInfo(join).(*NoopAnalysisInfosT)
 if !k||result!=entered{return nil,nil,nil,false}
 return pre,post,result,true
}
