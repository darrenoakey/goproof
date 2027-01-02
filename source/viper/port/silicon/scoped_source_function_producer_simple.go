// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Producer.scala143–167/209–238/403–410 actual selected Main single
// ordinary Boolean conjunct and original logger/analysis/snapshot rules.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/logging")
type sourceFunctionProduceBooleanWitness struct{
 self *sourceFunctionProduceBooleanWitness
 main *DefaultMainVerifierImpl
 module *sourceProducerModuleWitness
 hooks *sourceNoAnalysisHooksWitness
 infeasible *sourceInfeasiblePathWitness
 empty *sourceSnapshotEmptyConstraintWitness
 pair *sourceSnapshotCreatePairWitness
 bigAnd *sourceProducerBigAndWitness
 evaluator *sourceFunctionEvalWitness
 branch *sourceDeciderBranchWitness
 sorts *sourceAtomicSortModuleWitness
 recordClass,optionModule func()bool
 log func(*DefaultMainVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*ProduceRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
 debug func(*logging.Logger,func()(string,bool))bool
 positionString,nodeString func(silver.Exp)(string,bool)
 stateString func(*DefaultStateFormatter,*State,*LayeredPathConditionStack)(string,bool)
}
func(w *sourceFunctionProduceBooleanWitness)known(x *ProducerT,v *DefaultMainVerifierImpl)bool{
 return w!=nil&&w.self==w&&w.main==v&&v!=nil&&sourceMainVerifierKnown(&v.DefaultMainVerifierBase)&&sourceProducerModuleKnown(x,w.module)&&w.hooks!=nil&&w.infeasible!=nil&&w.empty!=nil&&w.evaluator!=nil&&w.branch!=nil&&w.sorts!=nil&&w.recordClass!=nil&&w.optionModule!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil&&w.debug!=nil&&w.positionString!=nil&&w.nodeString!=nil&&w.stateString!=nil
}
func sourceFunctionProduceSimpleKnown(a silver.Exp)bool{return sourceMethodBooleanExpressionKnown(a)||silver.ScopedSourceSiliconBooleanLocalKnown(a)}
func sourceFunctionProduceLog(v *DefaultMainVerifierImpl,w *sourceFunctionProduceBooleanWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceFunctionProduceSkipFalse(v *DefaultMainVerifierImpl,w *sourceFunctionProduceBooleanWitness)bool{
 x,k:=sourceInfeasiblePathModule(w.infeasible);if !k||!sourceInfeasiblePathKnown(x,w.infeasible){return false}
 // Original InfeasiblePath.canPathBeSkipped actual decider receiver,
 // current config short-circuit. False leaves by-name arguments unforced.
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider||!w.branch.known(d){return false}
 cfg,k:=w.branch.config();if !k||cfg!=v.sourceBase.config{return false}
 enabled,k:=w.branch.analyze(cfg);if !k{return false};if !enabled{return true}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return false};infeasible,k:=sourcePathStackMarkedInfeasible(pcs);return k&&!infeasible
}
func sourceFunctionProduceBooleanTlc(x *ProducerT,s *State,sf *sourceProducerSnapshotFunction,a silver.Exp,pve silver.PartialVerificationError,v *DefaultMainVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionProduceBooleanWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceSpecificationStateKnown(s)||!sourceFunctionContractKnown(a)||!sf.known()||!sourceFunctionProduceSkipFalse(v,w)||q==nil{return nil,false}
 log,k:=sourceFunctionProduceLog(v,w);if !k||!w.recordClass(){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider{return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 record,k:=sourceMethodNewProduceRecord(a,s,pcs);if !k{return nil,false}
 id,k:=w.open(log,record);if !k{return nil,false}
 logger:=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){pos,k:=w.positionString(a);if !k{return "",false};text,k:=w.nodeString(a);return "\nPRODUCE "+pos+": "+text,k}){return nil,false}
 logger=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
  formatter,k:=v.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v.sourceBase.formatter{return "",false}
  dec,k:=v.Decider().(*DefaultDeciderT);if !k{return "",false};p,k:=dec.Pcs().(*LayeredPathConditionStack);if !k{return "",false};return w.stateString(formatter,s,p)
 }){return nil,false}
 // Original regular expression fallback, same actual snapshot supporter.
 snap,k:=v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||snap!=v.sourceBase.snapshot||!w.empty.known(snap){return nil,false}
 constraint,k:=sourceSnapshotEmptyConstraint(snap,func()(Term,bool){sort,k:=sourceAtomicSort("Snap",w.sorts);if !k{return nil,false};return sf.apply(sort,v)},w.empty)
 if !k||!constraint.Known()||constraint.IsEmpty(){return nil,false}
 term:=constraint.Get();d,k=v.Decider().(*DefaultDeciderT);if !k||d!=v.sourceBase.decider||!w.branch.assume.known(d)||!w.optionModule(){return nil,false}
 debug,k:=sourceProducerDebug(x,w.module);if !k||debug||!sourceDeciderAssumeDebugNone(d,term,sourceoption.None[DebugExp](),infos,w.branch.assume){return nil,false}
 evaluator,k:=sourceEvaluatorModule(w.evaluator.module);if !k{return nil,false}
 return sourceFunctionEvalSimple(evaluator,s,a,pve,v,infos,func(s1 *State,t Term,newExp sourceoption.Option[silver.Exp],v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  d,k:=v1.Decider().(*DefaultDeciderT);if !k||d!=v1.sourceBase.decider||!w.branch.assume.known(d)||!w.optionModule(){return nil,false}
  debug,k:=sourceProducerDebug(x,w.module);if !k||debug||!sourceDeciderAssumeExpNone(d,t,sourceoption.None[silver.Exp](),newExp,infos,w.branch.assume){return nil,false}
  if s1.sourceInitialState.exhaleExt{return nil,false}
  l,k:=sourceFunctionProduceLog(v1,w);if !k||!w.close(l,id){return nil,false}
  return q(s1,v1)
 },w.evaluator)
}
func sourceFunctionProducerTlcsSelected(x *ProducerT,r *sourceProducerPrepared,q func(*State,*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionProduceBooleanWitness)(VerificationResult,bool){
 if r==nil||r.self!=r||!r.w.known(r.v)||!sourceSpecificationStateKnown(r.s)||!r.sf.known()||!r.as.Known()||!r.pves.Known()||q==nil{return nil,false}
 if r.as.IsEmpty(){return sourceProducerTlcsEmpty(r,q)}
 if !w.known(x,r.v)||r.pves.IsEmpty(){return nil,false}
 a,k:=silver.ScopedSourceProducerWhenInhaling(sourcewriterlist.Head(r.as));if !k||!sourceFunctionContractKnown(a){return nil,false}
 pve:=sourcewriterlist.Head(r.pves)
 d,k:=r.v.Decider().(*DefaultDeciderT);if !k||d!=r.v.sourceBase.decider{return nil,false}
 hooks,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,false}
 infos,k:=sourceNoAnalysisEnterNode(hooks,r.analysis,a.Info(),a,w.hooks);if !k||!sourceFunctionProduceSkipFalse(r.v,w){return nil,false}
 if sourcewriterlist.DropOne(r.as).IsEmpty(){return sourceFunctionProduceBooleanTlc(x,r.s,r.sf,a,pve,r.v,infos,func(s1 *State,v1 *DefaultMainVerifierImpl)(VerificationResult,bool){return q(s1,v1)},w)}
 // Original snapshotSupporter receiver before s,sf,a and actual
 // BigAnd receiver before independent as.tail. Only selected normal
 // createSnapshotPair return; original IllegalArgumentException held.
 snap,k:=r.v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||snap!=r.v.sourceBase.snapshot||!w.pair.known(snap)||w.pair.assume!=w.branch.assume||!w.bigAnd.known()||!w.bigAnd.astModule(){return nil,false}
 tail,k:=sourceProducerBigAnd(sourcewriterlist.DropOne(r.as),w.bigAnd);if !k{return nil,false}
 pair,k:=sourceMainSnapshotCreatePair(snap,r.s,r.sf,a,tail,r.v,infos,w.pair);if !k||pair==nil{return nil,false}
 return sourceFunctionProduceBooleanTlc(x,r.s,pair.first,a,pve,r.v,infos,func(s1 *State,v1 *DefaultMainVerifierImpl)(VerificationResult,bool){
  // Original independent tails inside Q, original analysisInfos.
  next:=&sourceProducerPrepared{s:s1,v:v1,w:r.w,sf:pair.second,as:sourcewriterlist.DropOne(r.as),pves:sourcewriterlist.DropOne(r.pves),analysis:r.analysis};next.self=next
  return sourceFunctionProducerTlcsSelected(x,next,q,w)
 },w)
}

// Technical Main contract shape, no actual extractor getter demand.
func sourceFunctionContractKnown(e silver.Exp)bool{
 if sourceFunctionProduceSimpleKnown(e)||silver.ScopedSourceSiliconBooleanResultKnown(e){return true}
 x,k:=e.(*silver.EqCmp);return k&&silver.ScopedSourceSiliconFunctionEqCmpKnown(x)
}
