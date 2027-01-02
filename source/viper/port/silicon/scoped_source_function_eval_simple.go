// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Evaluator.scala86–156/174–175 ordinary simple function body under
// the actual Main verifier, shared inherited debug Lazy, same recorder.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceFunctionEvalWitness struct{
 self *sourceFunctionEvalWitness
 module *sourceEvaluatorModuleWitness
 states *sourceSpecificationStateWitness
 hooks *sourceNoAnalysisHooksWitness
 noop *sourceNoopAnalysisWitness
 bools *sourceBooleanLiteralWitness
 recordClass,magicWandModule,optionModule func()bool
 log func(*DefaultMainVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*EvaluateRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
 eq *sourceFunctionEvalEqCmpWitness
 pveKnown func(silver.PartialVerificationError)bool
}
func(w *sourceFunctionEvalWitness)known(x *EvaluatorT)bool{return w!=nil&&w.self==w&&sourceEvaluatorModuleKnown(x,w.module)&&w.states.known()&&w.hooks!=nil&&w.noop.known()&&w.bools.known()&&w.recordClass!=nil&&w.magicWandModule!=nil&&w.optionModule!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil&&w.pveKnown!=nil}
func sourceFunctionEvalLog(v *DefaultMainVerifierImpl,w *sourceFunctionEvalWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceFunctionEvalSimple(x *EvaluatorT,s *State,e silver.Exp,pve silver.PartialVerificationError,v *DefaultMainVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,Term,sourceoption.Option[silver.Exp],*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionEvalWitness)(VerificationResult,bool){
 if !w.known(x)||!sourceSpecificationStateKnown(s)||s.sourceInitialState.specification.w!=w.states||!sourceFunctionEvalSelectedKnown(e,w)||!w.pveKnown(pve)||v==nil||!sourceMainVerifierKnown(&v.DefaultMainVerifierBase)||!sourceNoopAnalysisKnown(infos,w.noop)||q==nil{return nil,false}
 // Original actual logger before new EvaluateRecord then decider.pcs.
 log,k:=sourceFunctionEvalLog(v,w);if !k||!w.recordClass(){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider||!sourceDefaultDeciderKnown(d){return nil,false}
 p,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 rec,k:=sourceMethodNewEvaluateRecord(e,s,p);if !k{return nil,false}
 id,k:=w.open(log,rec);if !k{return nil,false}
 d,k=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider{return nil,false}
 h,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,false}
 a,k:=sourceNoAnalysisEnterNode(h,infos,e.Info(),e,w.hooks);if !k||a!=infos{return nil,false}
 if cmp,isEq:=e.(*silver.EqCmp);isEq{if !sourceFunctionEvalEqCmpDebug(s,cmp,v,w){return nil,false}}
 // Original selected ordinary leaf skips diagnostic branch; then
 // nonextended getEvalHeap and fresh source State.copy.
 if !w.magicWandModule(){return nil,false}
 s1,k:=sourceFunctionEvalCopy(s,s,132,w.states);if !k{return nil,false}
 if !w.optionModule(){return nil,false};debug,k:=sourceEvaluatorDebug(x,w.module);if !k||debug{return nil,false}
 opt:=sourceoption.None[silver.Exp]()
 // Original eval3 continuation restores captured heap then eval's
 // independently demanded logger and outer caller.
 finish:=func(s2 *State,term Term,opt sourceoption.Option[silver.Exp],v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  if !sourceSelectedTermKnown(term)||!opt.Known(){return nil,false}
  s4,k:=sourceFunctionEvalCopy(s2,s,232,w.states);if !k{return nil,false}
  log,k:=sourceFunctionEvalLog(v1,w);if !k||!w.close(log,id){return nil,false}
  return q(s4,term,opt,v1)
 }
 var term Term
 switch local:=e.(type){
 case *silver.EqCmp:return sourceFunctionEvalEqCmp(x,s1,local,pve,v,a,finish,w)
 case *silver.TrueLit:term,k=sourceBooleanLiteralAccess(true,w.bools)
 case *silver.FalseLit:term,k=sourceBooleanLiteralAccess(false,w.bools)
 case *silver.LocalVar,*silver.Result:
  key:=local.(silver.AbstractLocalVar)
  term,k=sourceEvaluatorStoreTerm(s1.sourceInitialState.store,key);if !k{return nil,false}
  opt,k=sourceEvaluatorStoreExp(s1.sourceInitialState.store,key)
 default:return nil,false
 }
 if !k{return nil,false};return finish(s1,term,opt,v)
}

// The selected Main AbstractLocalVar includes the actual source Result
// case class; ordinary Worker evaluation admits no additional case.
func sourceFunctionEvalLeafKnown(e silver.Exp)bool{
 if sourceEvaluatorSimpleExpressionKnown(e){return true}
 x,k:=e.(*silver.Result);return k&&silver.ScopedSourceFunctionResultKnown(x)
}

// Actual selected ordinary function body: local/literal and EqCmp of
// two ordinary LocalVars. Result references remain postcondition-only.
func sourceFunctionBodyExpressionKnown(e silver.Exp)bool{
 if sourceEvaluatorSimpleExpressionKnown(e){return true}
 q,k:=e.(*silver.EqCmp);return k&&silver.ScopedSourceSiliconLocalEqCmpKnown(q)
}
