// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultStateConsolidator.consolidate reachable prefix
// through initialHeaps.foldLeft initial accumulator. No completed
// state exposed before original merge/property/upper-bound body.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDefaultConsolidationWitness struct{
 self *sourceDefaultConsolidationWitness
 owner *DefaultStateConsolidator
 noop *sourceNoopAnalysisWitness
 strings *silver.ScopedSourceSiliconStringInfoWitness
 origin *silver.ScopedSourceSiliconOriginWitness
 recordClass func()bool
 log func(Verifier)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*CommentRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
}
func(w *sourceDefaultConsolidationWitness)known(x *DefaultStateConsolidator)bool{
 return w!=nil&&w.self==w&&w.owner==x&&sourceDefaultConsolidatorKnown(x)&&w.noop.known()&&w.strings!=nil&&w.origin!=nil&&w.recordClass!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil
}
func sourceDefaultConsolidationLog(v Verifier,base *sourceBaseVerifierOwner,w *sourceDefaultConsolidationWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!base.symbEx.Known()||base.symbEx.IsEmpty(){return nil,false};return l,l==base.symbEx.Get()
}
type sourceConsolidationFoldPair struct{recorder FunctionRecorder;heaps sourcewriterlist.List[Heap]}
type sourceDefaultConsolidationPending struct{
 self *sourceDefaultConsolidationPending
 x *DefaultStateConsolidator;w *sourceDefaultConsolidationWitness
 v Verifier;s *State;base *sourceBaseVerifierOwner
 outerScope int32;infos *NoopAnalysisInfosT
 initialHeaps sourcewriterlist.List[Heap]
 initial *sourceConsolidationFoldPair
}
func sourceDefaultConsolidationPrefix(x *DefaultStateConsolidator,s *State,v Verifier,w *sourceDefaultConsolidationWitness)(*sourceDefaultConsolidationPending,bool){
 base,k:=sourceConsolidatorBase(v,s);if !k||!w.known(x)||x.sourceDefault.base!=base{return nil,false}
 // Original early marked-infeasible guard; selected reachable only.
 marked,k:=sourceDefaultConsolidatorInfeasible(x,s,v);if !k||marked{return nil,false}
 // Original class before literal/state and actual decider.pcs, then
 // independently actual logger receiver and openScope.
 if !w.recordClass(){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=base.decider{return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 record,k:=sourceNewSelectedCommentRecord("state consolidation",s,pcs);if !k{return nil,false}
 log,k:=sourceDefaultConsolidationLog(v,base,w);if !k{return nil,false};id,k:=w.open(log,record);if !k{return nil,false}
 // Original decider.defaultAnalysisInfos receiver before unique info
 // and stable OriginType.Internal args, same actual Noop identity.
 d,k=v.Decider().(*DefaultDeciderT);if !k||d!=base.decider{return nil,false}
 n,k:=sourceDefaultDeciderAnalysisInfos(d,w.noop);if !k{return nil,false}
 info,k:=silver.ScopedSourceSiliconCreateUniqueStringDependencyInfo("state consolidation",w.strings);if !k{return nil,false}
 origin,k:=silver.ScopedSourceSiliconOriginInternal(w.origin);if !k{return nil,false}
 infos,k:=n.WithInfo2(info,origin).(*NoopAnalysisInfosT);if !k||infos!=n||!sourceNoopAnalysisKnown(infos,w.noop){return nil,false}
 // Original two independent prover receivers, deferred comment then
 // config.proverSaturationTimeouts.beforeIteration.
 d,k=v.Decider().(*DefaultDeciderT);if !k||d!=base.decider{return nil,false}
 p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||p!=d.sourceDecider.prover{return nil,false};if _,k:=sourceZ3BoundOperations(p);!k{return nil,false}
 p.Comment(func()string{return "[state consolidation]"})
 d,k=v.Decider().(*DefaultDeciderT);if !k||d!=base.decider{return nil,false}
 p,k=d.Prover().(*Z3ProverStdIOImpl);if !k||p!=d.sourceDecider.prover{return nil,false}
 config:=x.config;if config!=base.config||config.sourceSaturation==nil{return nil,false}
 timeouts,k:=sourceConfigSaturationModule(config,config.sourceSaturation);if !k||!sourceZ3BoundSaturate(p,timeouts.sourceTimeouts.values[4]){return nil,false}
 // Original right-assoc by-value s.h before reserveHeaps, retained
 // actual List prepend, then separate functionRecorder/Nil tuple.
 state:=s.sourceInitialState;h:=state.heap;reserve:=state.reserveHeaps
 if !sourceStateHeapKnown(h)||!reserve.Known(){return nil,false}
 heaps:=sourcewriterlist.Cons[Heap](h,reserve)
 var fr FunctionRecorder
 if sourceMethodExecutionStateKnown(s){fr=state.recorder}else{fr=state.functionRecorder}
 if !sourceConsolidationRecorderKnown(fr){return nil,false}
 initial:=&sourceConsolidationFoldPair{recorder:fr,heaps:sourcewriterlist.Nil[Heap]()}
 out:=&sourceDefaultConsolidationPending{x:x,w:w,v:v,s:s,base:base,outerScope:id,infos:infos,initialHeaps:heaps,initial:initial};out.self=out
 return out,true
}
