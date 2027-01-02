// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual selected DefaultMethodSupporter verify composition; no
// arbitrary callback may replace original body on this marked route.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMethodVerifyCompositionWitness struct{
 self *sourceMethodVerifyCompositionWitness
 supporter *DefaultMethodSupporterT
 prefix *sourceMethodVerifyPrefixWitness
 store *sourceMethodStoreWitness
 state *sourceMethodVerifyStateWitness
 pre *sourceMethodPreExecutionWitness
 execution *sourceMethodNestedExecutionWitness
}
func(w *sourceMethodVerifyCompositionWitness)known(x *DefaultMethodSupporterT)bool{
 if w==nil||w.self!=w||w.supporter!=x||!w.prefix.known(x)||w.store==nil||w.store.self!=w.store||w.store.prefix!=w.prefix||!w.state.known()||w.state.store!=w.store||w.pre==nil||w.pre.self!=w.pre||w.pre.state!=w.state||w.execution==nil||w.execution.pre!=w.pre{return false}
 actual,k:=x.verifier.(*WorkerVerifierImpl);return k&&w.execution.known(actual)
}
func sourceMethodVerifySelected(x *DefaultMethodSupporterT,s *State,m *silver.Method,w *sourceMethodVerifyCompositionWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if !w.known(x)||!sourceMethodQueuedStateKnown(s)||s.sourceInitialState.queuedMethod.method!=m{return no,false}
 p,k:=sourceMethodVerifyPrefix(x,s,m,w.prefix);if !k{return no,false}
 store,k:=sourceMethodVerifyStore(p,w.store);if !k{return no,false}
 state,k:=sourceMethodVerifyState(store,w.state);if !k{return no,false}
 ready,k:=sourceMethodVerifyPreExecution(state,w.pre);if !k{return no,false}
 return sourceMethodNestedExecution(ready,w.execution)
}
