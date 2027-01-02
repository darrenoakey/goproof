// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Evaluator.scala86–156 selected actual ordinary TrueLit/FalseLit
// with default nonextended State and disabled debug recording.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceEvaluatorBooleanWitness struct{
 self *sourceEvaluatorBooleanWitness
 module *sourceEvaluatorModuleWitness
 states *sourceMethodNestedStateWitness
 hooks *sourceNoAnalysisHooksWitness
 noop *sourceNoopAnalysisWitness
 bools *sourceBooleanLiteralWitness
 recordClass,magicWandModule,optionModule func()bool
 log func(*WorkerVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*EvaluateRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
 pveKnown func(silver.PartialVerificationError)bool
}
func(w *sourceEvaluatorBooleanWitness)known(x *EvaluatorT)bool{return w!=nil&&w.self==w&&sourceEvaluatorModuleKnown(x,w.module)&&w.states.known()&&w.hooks!=nil&&w.noop.known()&&w.bools.known()&&w.recordClass!=nil&&w.magicWandModule!=nil&&w.optionModule!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil&&w.pveKnown!=nil}
func sourceEvaluatorBooleanLog(v *WorkerVerifierImpl,w *sourceEvaluatorBooleanWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceEvaluatorBoolean(x *EvaluatorT,s *State,e silver.Exp,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,Term,sourceoption.Option[silver.Exp],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceEvaluatorBooleanWitness)(VerificationResult,bool){
 if !w.known(x)||!sourceMethodExecutionStateKnown(s)||!sourceEvaluatorSimpleExpressionKnown(e)||!w.pveKnown(pve)||v==nil||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||!sourceNoopAnalysisKnown(infos,w.noop)||q==nil{return nil,false}
 // Original logger receiver before new class and actual e,s,v.decider.pcs.
 log,k:=sourceEvaluatorBooleanLog(v,w);if !k||!w.recordClass(){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
 p,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 rec,k:=sourceMethodNewEvaluateRecord(e,s,p);if !k{return nil,false}
 id,k:=w.open(log,rec);if !k{return nil,false}
 // Original independently actual v.decider.analysisHooks then
 // already evaluated analysisInfos, e.info and e. Default identity.
 d,k=v.Decider().(*DefaultDeciderT);if !k{return nil,false}
 h,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,false}
 a,k:=sourceNoAnalysisEnterNode(h,infos,e.Info(),e,w.hooks);if !k||a!=infos{return nil,false}
 // eval3 first debug pattern TrueLit/FalseLit performs no callbacks.
 // Actual nonextended getEvalHeap and fresh original State.copy.
 if !w.magicWandModule(){return nil,false}
 s1,k:=sourceEvaluatorEnterState(s,w.states);if !k{return nil,false}
 // eval2 original Option.when(debugOn)(e), false leaves body unforced.
 if !w.optionModule(){return nil,false}
 debug,k:=sourceEvaluatorDebug(x,w.module);if !k||debug{return nil,false}
 opt:=sourceoption.None[silver.Exp]()
 var term Term
 switch local:=e.(type){case *silver.TrueLit:term,k=sourceBooleanLiteralAccess(true,w.bools);case *silver.FalseLit:term,k=sourceBooleanLiteralAccess(false,w.bools);case *silver.LocalVar:
  // Original AbstractLocalVar fallback after LocalVarWithVersion
  // type mismatch: independent s.g(x) and s.g.getExp(x).
  term,k=sourceEvaluatorStoreTerm(s1.sourceInitialState.store,local);if !k{return nil,false}
  opt,k=sourceEvaluatorStoreExp(s1.sourceInitialState.store,local)
 default:return nil,false}
 if !k||!sourceSelectedTermKnown(term)||!opt.Known(){return nil,false}
 // eval3 continuation: independent recordPossibleTriggers false then
 // original restoration copy, before eval wrapper closes scope/Q.
 s4,k:=sourceEvaluatorLeaveState(s1,s,w.states);if !k{return nil,false}
 log,k=sourceEvaluatorBooleanLog(v,w);if !k||!w.close(log,id){return nil,false}
 return q(s4,term,opt,v)
}
