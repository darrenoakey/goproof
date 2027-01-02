// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Consumer.scala96–140 selected actual function Main empty List,
// returnSnap=false and original continuation copy.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourceFunctionConsumeEmptyWitness struct{
 self *sourceFunctionConsumeEmptyWitness
 module *sourceConsumerModuleWitness
 main *DefaultMainVerifierImpl
 state *sourceSpecificationStateWitness
 listBufferModule,listBufferVarargs func()bool
}
func(w *sourceFunctionConsumeEmptyWitness)known(x *ConsumerT,v *DefaultMainVerifierImpl)bool{return w!=nil&&w.self==w&&sourceConsumerModuleKnown(x,w.module)&&w.main==v&&v!=nil&&sourceMainVerifierKnown(&v.DefaultMainVerifierBase)&&w.state.known()&&w.listBufferModule!=nil&&w.listBufferVarargs!=nil}
func sourceFunctionConsumesEmpty(x *ConsumerT,s *State,as sourcewriterlist.List[silver.Exp],pvef func(silver.Exp)(silver.PartialVerificationError,bool),v *DefaultMainVerifierImpl,analysis *NoopAnalysisInfosT,q func(*State,sourceoption.Option[Term],*DefaultMainVerifierImpl)(VerificationResult,bool),w *sourceFunctionConsumeEmptyWitness)(VerificationResult,bool){
 if !w.known(x,v)||!sourceSpecificationStateKnown(s)||s.sourceInitialState.specification.w!=w.state||!as.Known()||!as.IsEmpty()||pvef==nil||q==nil||analysis==nil||analysis.sourceNoop==nil||!sourceNoopAnalysisKnown(analysis,analysis.sourceNoop.witness){return nil,false}
 // Original two independent ListBuffer factories then empty as.foreach.
 allTlcs,k:=sourceProducerNewListBuffer[silver.Exp](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 allPves,k:=sourceProducerNewListBuffer[silver.PartialVerificationError](w.listBufferModule,w.listBufferVarargs);if !k{return nil,false}
 tlcs,k:=allTlcs.Result();if !k{return nil,false}
 // Original s.h before independent allPves.result and false empty
 // consumeTlcs continuation with canonical None.
 h:=s.sourceInitialState.heap
 pves,k:=allPves.Result();if !k||!tlcs.IsEmpty()||!pves.IsEmpty(){return nil,false}
 snap:=sourceoption.None[Term]()
 n,k:=sourceFunctionEvalCopy(s,s,26,w.state);if !k||n.sourceInitialState.heap!=h{return nil,false}
 // None.map never calls the by-name snapshot finalizer.
 return q(n,snap,v)
}
