// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Evaluator.scala105–171 and 1240–1265 selected Main EqCmp.
// Actual recursive eval of retained atomic Var/Result operands.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionEvalEqCmpWitness struct{
 self *sourceFunctionEvalEqCmpWitness
 root *sourceFunctionEvalWitness
 equals *sourceEqualsEffects
 extractor func(*silver.EqCmp)bool
 positionString,nodeString func(silver.Exp)(string,bool)
 debug func(*logging.Logger,func()(string,bool))bool
 stateString func(*DefaultStateFormatter,*State,*LayeredPathConditionStack)(string,bool)
 lhsLabel func()(scala21318treeseqmap.SourceTreeSeqKey,bool)
}
func(w *sourceFunctionEvalEqCmpWitness)known(root *sourceFunctionEvalWitness)bool{return w!=nil&&w.self==w&&w.root==root&&root.eq==w&&w.equals.known()&&w.equals.bools==root.bools&&w.extractor!=nil&&w.positionString!=nil&&w.nodeString!=nil&&w.debug!=nil&&w.stateString!=nil&&w.lhsLabel!=nil}
func sourceFunctionEvalSelectedKnown(e silver.Exp,root *sourceFunctionEvalWitness)bool{
 if sourceFunctionEvalLeafKnown(e){return true}
 cmp,k:=e.(*silver.EqCmp);return k&&root!=nil&&root.eq.known(root)&&silver.ScopedSourceSiliconFunctionEqCmpKnown(cmp)
}
func sourceFunctionEvalEqCmpDebug(s *State,e *silver.EqCmp,v *DefaultMainVerifierImpl,root *sourceFunctionEvalWitness)bool{
 w:=root.eq
 if !w.known(root)||!sourceSpecificationStateKnown(s)||!silver.ScopedSourceSiliconFunctionEqCmpKnown(e){return false}
 logger:=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){pos,k:=w.positionString(e);if !k{return "",false};str,k:=w.nodeString(e);return "\nEVAL "+pos+": "+str,k}){return false}
 logger=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
  fmt,k:=v.StateFormatter().(*DefaultStateFormatter);if !k||fmt!=v.sourceBase.formatter{return "",false}
  d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider{return "",false}
  pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return "",false};return w.stateString(fmt,s,pcs)
 }){return false}
 // Original selected None/Nil and independent oldHeaps.get(lhs).
 o:=s.sourceInitialState;if !o.partiallyConsumed.IsEmpty()||!o.reserveHeaps.IsEmpty(){return false}
 old,k:=o.oldHeaps.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k||!old.Known(){return false}
 key,k:=w.lhsLabel();if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,"lhs"){return false}
 heap,k:=old.Get(key);if !k||!heap.Known()||!heap.IsEmpty(){return false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider{return false}
 p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k{return false};if _,k:=sourceZ3BoundOperations(p);!k{return false}
 p.Comment(func()string{text,k:=w.nodeString(e);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual EqCmp formatter unavailable"})};return "[eval] "+text})
 return true
}
func sourceFunctionEvalEqCmp(x *EvaluatorT,s *State,e *silver.EqCmp,pve silver.PartialVerificationError,v *DefaultMainVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,Term,sourceoption.Option[silver.Exp],*DefaultMainVerifierImpl)(VerificationResult,bool),root *sourceFunctionEvalWitness)(VerificationResult,bool){
 w:=root.eq;if !w.known(root)||!silver.ScopedSourceSiliconFunctionEqCmpKnown(e)||q==nil||!w.extractor(e){return nil,false}
 // Original extractor arguments then Equals receiver before nested
 // eval(s,left), eval(s1,right), and actual termOp.
 l,r,k:=silver.ScopedSourceSiliconEqCmpFields(e);if !k{return nil,false}
 eq,k:=sourceEqualsModule(w.equals);if !k{return nil,false}
 return sourceFunctionEvalSimple(x,s,l,pve,v,infos,func(s1 *State,t0 Term,e0 sourceoption.Option[silver.Exp],v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  return sourceFunctionEvalSimple(x,s1,r,pve,v1,infos,func(s2 *State,t1 Term,e1 sourceoption.Option[silver.Exp],v2 *DefaultMainVerifierImpl)(VerificationResult,bool){
   a,ak:=t0.(*Var);b,bk:=t1.(*Var);if !ak||!bk{return nil,false}
   result,k:=sourceEqualsApplyVars(eq,a,b,w.equals);if !k{return nil,false}
   if !root.optionModule(){return nil,false};debug,k:=sourceEvaluatorDebug(x,root.module);if !k||debug{return nil,false}
   _,_=e0,e1
   return q(s2,result,sourceoption.None[silver.Exp](),v2)
  },root)
 },root)
}
