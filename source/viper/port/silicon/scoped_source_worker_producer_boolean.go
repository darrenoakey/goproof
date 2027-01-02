// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Producer.scala143–167,209–238,403–410 selected one ordinary Boolean
// conjunct, false debug, nonextended heap and feasible path.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/logging")
type sourceWorkerProduceBooleanWitness struct{
 self *sourceWorkerProduceBooleanWitness
 module *sourceProducerModuleWitness
 hooks *sourceNoAnalysisHooksWitness
 infeasible *sourceInfeasiblePathWitness
 empty *sourceSnapshotEmptyConstraintWitness
 evaluator *sourceEvaluatorBooleanWitness
 decider *sourceDeciderAssumeWitness
 sorts *sourceAtomicSortModuleWitness
 pair *sourceSnapshotCreatePairWitness
 bigAnd *sourceProducerBigAndWitness
 recordClass,optionModule func()bool
 log func(*WorkerVerifierImpl)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*ProduceRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
 debug func(*logging.Logger,func()(string,bool))bool
 positionString,nodeString func(silver.Exp)(string,bool)
 stateString func(*DefaultStateFormatter,*State,*LayeredPathConditionStack)(string,bool)
 wellDefined func(silver.Exp,*silver.Program)(bool,bool)
}
func(w *sourceWorkerProduceBooleanWitness)known(x *ProducerT)bool{
 return w!=nil&&w.self==w&&sourceProducerModuleKnown(x,w.module)&&w.hooks!=nil&&w.infeasible!=nil&&w.empty!=nil&&w.evaluator!=nil&&w.decider!=nil&&w.sorts!=nil&&w.recordClass!=nil&&w.optionModule!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil&&w.debug!=nil&&w.positionString!=nil&&w.nodeString!=nil&&w.stateString!=nil&&w.wellDefined!=nil
}
func sourceWorkerProduceLog(v *WorkerVerifierImpl,w *sourceWorkerProduceBooleanWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!v.sourceBase.symbEx.Known()||v.sourceBase.symbEx.IsEmpty(){return nil,false};return l,l==v.sourceBase.symbEx.Get()
}
func sourceWorkerProduceSkipFalse(s *State,e silver.Exp,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,w *sourceWorkerProduceBooleanWitness)bool{
 x,k:=sourceInfeasiblePathModule(w.infeasible);if !k{return false}
 // Original actual by-name !Expressions.isKnownWellDefined(...Some
 // program) and analysisInfos; selected false skip does not force.
 skip,k:=sourceInfeasibleCanSkipFalse(x,v,func()(bool,bool){yes,k:=w.wellDefined(e,s.sourceInitialState.args.program);return !yes,k},true,func()(*NoopAnalysisInfosT,bool){return infos,true},w.infeasible)
 return k&&!skip
}
func sourceWorkerProduceBooleanTlc(x *ProducerT,s *State,sf *sourceWorkerProducerSnapshotFunction,a silver.Exp,pve silver.PartialVerificationError,v *WorkerVerifierImpl,infos *NoopAnalysisInfosT,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerProduceBooleanWitness)(VerificationResult,bool){
 if !w.known(x)||!sourceMethodExecutionStateKnown(s)||!sourceMethodBooleanContractKnown(a)||!sf.known()||!sourceWorkerProduceSkipFalse(s,a,v,infos,w)||q==nil{return nil,false}
 // Original wrappedProduceTlc log receiver before record class,
 // then retained a,s and actual v.decider.pcs.
 log,k:=sourceWorkerProduceLog(v,w);if !k||!w.recordClass(){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 record,k:=sourceMethodNewProduceRecord(a,s,pcs);if !k{return nil,false}
 id,k:=w.open(log,record);if !k{return nil,false}
 // Original produceTlc two independent by-name Logger calls.
 logger:=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){pos,k:=w.positionString(a);if !k{return "",false};text,k:=w.nodeString(a);return "\nPRODUCE "+pos+": "+text,k}){return nil,false}
 logger=v.Logger();if logger==nil||!w.debug(logger,func()(string,bool){
  formatter,k:=v.StateFormatter().(*DefaultStateFormatter);if !k||formatter!=v.sourceBase.formatter{return "",false}
  dec,k:=v.Decider().(*DefaultDeciderT);if !k{return "",false};p,k:=dec.Pcs().(*LayeredPathConditionStack);if !k{return "",false};return w.stateString(formatter,s,p)
 }){return nil,false}
 // Original regular expression fallback; actual Boolean type excludes
 // earlier implication/conditional/Let/access/quantified/wand cases.
 snap,k:=v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||snap!=v.sourceBase.snapshot||!w.empty.known(snap){return nil,false}
 constraint,k:=sourceSnapshotEmptyConstraint(snap,func()(Term,bool){
  sort,k:=sourceAtomicSort("Snap",w.sorts);if !k{return nil,false};return sf.apply(sort,v)
 },w.empty);if !k||!constraint.Known()||constraint.IsEmpty(){return nil,false}
 // Original Option.foreach Some branch, actual decider before
 // independent Option.when(producer.debugOn) false; no DebugExp body.
 term:=constraint.Get();d,k=v.Decider().(*DefaultDeciderT);if !k||!w.decider.known(d)||!w.optionModule(){return nil,false}
 debug,k:=sourceProducerDebug(x,w.module);if !k||debug||!sourceDeciderAssumeDebugNone(d,term,sourceoption.None[DebugExp](),infos,w.decider){return nil,false}
 // Original evaluator module receiver before eval arguments.
 eval,k:=sourceEvaluatorModule(w.evaluator.module);if !k{return nil,false}
 return sourceEvaluatorBoolean(eval,s,a,pve,v,infos,func(s1 *State,t Term,newExp sourceoption.Option[silver.Exp],v1 *WorkerVerifierImpl)(VerificationResult,bool){
  d,k:=v1.Decider().(*DefaultDeciderT);if !k||!w.decider.known(d)||!w.optionModule(){return nil,false}
  debug,k:=sourceProducerDebug(x,w.module);if !k||debug||!sourceDeciderAssumeExpNone(d,t,sourceoption.None[silver.Exp](),newExp,infos,w.decider){return nil,false}
  // Original Q selected nonextended retains same State then wrapped
  // continuation actual v1.symbExLog.closeScope and caller.
  if s1.sourceInitialState.exhaleExt{return nil,false}
  l,k:=sourceWorkerProduceLog(v1,w);if !k||!w.close(l,id){return nil,false}
  return q(s1,v1)
 },w.evaluator)
}
func sourceWorkerProducerTlcsSelected(x *ProducerT,r *sourceWorkerProducerPrepared,q func(*State,*WorkerVerifierImpl)(VerificationResult,bool),w *sourceWorkerProduceBooleanWitness)(VerificationResult,bool){
 if r==nil||r.self!=r||!r.w.known(r.v)||!sourceMethodExecutionStateKnown(r.s)||!r.sf.known()||!r.as.Known()||!r.pves.Known()||q==nil{return nil,false}
 if r.as.IsEmpty(){return sourceWorkerProducerTlcsEmpty(r,q)}
 if !w.known(x)||r.pves.IsEmpty(){return nil,false}
 // Original head.whenInhaling then independent pves.head.
 a,k:=silver.ScopedSourceProducerWhenInhaling(sourcewriterlist.Head(r.as));if !k||!sourceMethodBooleanContractKnown(a){return nil,false}
 pve:=sourcewriterlist.Head(r.pves)
 d,k:=r.v.Decider().(*DefaultDeciderT);if !k{return nil,false}
 hooks,k:=sourceDefaultDeciderAnalysisHooks(d,w.hooks);if !k{return nil,false}
 infos,k:=sourceNoAnalysisEnterNode(hooks,r.analysis,a.Info(),a,w.hooks);if !k||!sourceWorkerProduceSkipFalse(r.s,a,r.v,infos,w){return nil,false}
 // Original single conjunct branch after first skip; repeated skip
 // inside wrappedProduceTlc. Positive multiple original try body.
 if sourcewriterlist.DropOne(r.as).IsEmpty(){
  return sourceWorkerProduceBooleanTlc(x,r.s,r.sf,a,pve,r.v,infos,func(s1 *State,v1 *WorkerVerifierImpl)(VerificationResult,bool){return q(s1,v1)},w)
 }
 // Actual snapshotSupporter receiver before s,sf,a and AST.BigAnd
 // module before independent as.tail. Only normal return selected,
 // original IllegalArgumentException catch alternative held.
 snap,k:=r.v.SnapshotSupporter().(*DefaultSnapshotSupporter);if !k||snap!=r.v.sourceBase.snapshot||!w.pair.known(snap)||w.pair.assume!=w.decider||!w.bigAnd.known()||!w.bigAnd.astModule(){return nil,false}
 tail,k:=sourceProducerBigAnd(sourcewriterlist.DropOne(r.as),w.bigAnd);if !k{return nil,false}
 pair,k:=sourceSnapshotCreatePair(snap,r.s,r.sf,a,tail,r.v,infos,w.pair);if !k||pair==nil{return nil,false}
 return sourceWorkerProduceBooleanTlc(x,r.s,pair.first,a,pve,r.v,infos,func(s1 *State,v1 *WorkerVerifierImpl)(VerificationResult,bool){
  // Original recursive produceTlcs with sf1 and independent
  // as.tail/pves.tail only after local Q; original analysisInfos
  // not current entered infos. Fresh technical owner view only.
  next:=&sourceWorkerProducerPrepared{s:s1,v:v1,w:r.w,sf:pair.second,as:sourcewriterlist.DropOne(r.as),pves:sourcewriterlist.DropOne(r.pves),analysis:r.analysis};next.self=next
  return sourceWorkerProducerTlcsSelected(x,next,q,w)
 },w)
}
