// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Evaluator.scala105–144,158–159 and 1253–1265 actual selected
// EqCmp of two ordinary LocalVars, atomic Var results.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceEvaluatorEqCmpWitness struct{
 self *sourceEvaluatorEqCmpWitness
 root *sourceEvaluatorBooleanWitness
 equals *sourceEqualsEffects
 extractor func(*silver.EqCmp)bool
 positionString,nodeString func(silver.Exp)(string,bool)
 debug func(*logging.Logger,func()(string,bool))bool
 stateString func(*DefaultStateFormatter,*State,*LayeredPathConditionStack)(string,bool)
 lhsLabel func()(scala21318treeseqmap.SourceTreeSeqKey,bool)
}
func(w *sourceEvaluatorEqCmpWitness)known(root *sourceEvaluatorBooleanWitness)bool{return w!=nil&&w.self==w&&w.root==root&&root.eq==w&&w.equals.known()&&w.extractor!=nil&&w.positionString!=nil&&w.nodeString!=nil&&w.debug!=nil&&w.stateString!=nil&&w.lhsLabel!=nil}
func sourceEvaluatorEqCmpDebug(s *State,e *silver.EqCmp,v *WorkerVerifierImpl,w *sourceEvaluatorEqCmpWitness,root *sourceEvaluatorBooleanWitness)bool{
 if !w.known(root)||!sourceMethodExecutionStateKnown(s)||!silver.ScopedSourceSiliconLocalEqCmpKnown(e){return false}
 // Original non-leaf eval3 two independent Logger receivers,
 // actual by-name source position/expression and state formatter.
 logger:=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){pos,k:=w.positionString(e);if !k{return "",false};text,k:=w.nodeString(e);return "\nEVAL "+pos+": "+text,k}){return false}
 logger=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
  formatter,k:=v.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v.sourceBase.formatter{return "",false}
  d,k:=v.Decider().(*DefaultDeciderT);if !k{return "",false};pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return "",false}
  return w.stateString(formatter,s,pcs)
 }){return false}
 // Original independent optional partial/reserve logging: selected
 // None/Nil. Then actual oldHeaps.get(MAGIC_WAND_LHS_STATE_LABEL).
 o:=s.sourceInitialState;if !o.partiallyConsumed.IsEmpty()||!o.reserveHeaps.IsEmpty(){return false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k||!old.Known(){return false}
 key,k:=w.lhsLabel();if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,"lhs"){return false}
 heap,k:=old.Get(key);if !k||!heap.Known()||!heap.IsEmpty(){return false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k{return false};p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k{return false};if _,k:=sourceZ3BoundOperations(p);!k{return false}
 p.Comment(func()string{text,k:=w.nodeString(e);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual EqCmp formatter unavailable"})};return "[eval] "+text})
 return true
}
func sourceEvaluatorEqCmp(x *EvaluatorT,s *State,e *silver.EqCmp,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,Term,sourceoption.Option[silver.Exp],*WorkerVerifierImpl)(VerificationResult,bool),w *sourceEvaluatorEqCmpWitness,root *sourceEvaluatorBooleanWitness)(VerificationResult,bool){
 if !root.known(x)||!w.known(root)||!silver.ScopedSourceSiliconLocalEqCmpKnown(e)||q==nil||!w.extractor(e){return nil,false}
 // Original case EqCmp extractor then e0,e1 before actual Equals
 // receiver passed to evalBinOp; retained module evaluated once.
 left,right,k:=silver.ScopedSourceSiliconEqCmpFields(e);if !k{return nil,false}
 eq,k:=sourceEqualsModule(w.equals);if !k{return nil,false}
 return sourceEvaluatorBoolean(x,s,left,pve,v,infos,func(s1 *State,t0 Term,e0New sourceoption.Option[silver.Exp],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  return sourceEvaluatorBoolean(x,s1,right,pve,v1,infos,func(s2 *State,t1 Term,e1New sourceoption.Option[silver.Exp],v2 *WorkerVerifierImpl)(VerificationResult,bool){
   a,ak:=t0.(*Var);b,bk:=t1.(*Var);if !ak||!bk{return nil,false}
   result,k:=sourceEqualsApplyVars(eq,a,b,w.equals);if !k{return nil,false}
   // Original evalBinOp Q then independent Option.when(debugOn):
   // false branch does not get either operand Option/metadata.
   if !root.optionModule(){return nil,false}
   debug,k:=sourceEvaluatorDebug(x,root.module);if !k||debug{return nil,false}
   _,_=e0New,e1New
   return q(s2,result,sourceoption.None[silver.Exp](),v2)
  },root)
 },root)
}
