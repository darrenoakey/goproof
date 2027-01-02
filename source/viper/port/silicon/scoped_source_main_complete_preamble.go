// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultMainVerifier 189–240 selected complete preamble.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver";"strings")
type sourceMainCompletePreambleEffects struct{
 self *sourceMainCompletePreambleEffects;verifier DefaultMainVerifier
 prefix *sourceMainVerifierPrefixEffects
 analysis *sourceMainPreambleAnalysisEffects
 z3Binding *sourceMainZ3PreambleBinding
 saturation *sourceConfigSaturationWitness
 saturate func(ProverLike,sourceoption.Option[*ProverStateSaturationTimeout])bool
}
type sourceMainCompletePreamble struct{program *silver.Program;data *sourceMainPreambleDataPair}
func sourceAllProversSaturate(sink AllProvers,data sourceoption.Option[*ProverStateSaturationTimeout],w *sourceMainCompletePreambleEffects)bool{
 if w==nil||w.self!=w||w.prefix==nil||w.saturate==nil||!data.Known()||data.IsDefined()&&!sourceStateSaturationTimeoutKnown(data.Get()){return false}
 p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||p.mainVerifier!=w.verifier||!w.prefix.comments.known(p.mainVerifier){return false}
 c:=w.prefix.comments
 decider,k:=c.decider(p.mainVerifier);if !k||decider==nil{return false};prover,k:=c.prover(decider);if !k||prover==nil||!w.saturate(prover,data){return false}
 manager,k:=c.poolManager(p.mainVerifier);if !k||manager==nil{return false};pooled,k:=c.pooled(manager);return k&&pooled!=nil&&w.saturate(pooled,data)
}
func sourceMainPrepareCompletePreamble(v DefaultMainVerifier,original *silver.Program,input sourceoption.Option[string],w *sourceMainCompletePreambleEffects)(*sourceMainCompletePreamble,bool){
 if v==nil||w==nil||w.self!=w||w.verifier!=v||!w.prefix.known(v)||!w.analysis.known(v)||w.saturation==nil||!w.saturation.known(w.prefix.config)||w.saturate==nil||w.prefix.comments!=w.analysis.wrappers.preamble.comments{return nil,false}
 program,k:=sourceMainVerifierPreparePreamble(v,original,input,w.prefix);if !k{return nil,false}
 // Original allProvers argument after successful static preamble.
 sink,k:=w.prefix.allProvers(v);if !k||sink==nil{return nil,false};data,k:=sourceMainAnalyzePreamble(v,program,sink,w.analysis);if !k||data==nil{return nil,false}
 sink,k=w.prefix.allProvers(v);if !k||sink==nil||!sourceAllProversComment(sink,func()(string,bool){return "End preamble",true},w.prefix.comments){return nil,false}
 sink,k=w.prefix.allProvers(v);if !k||sink==nil||!sourceAllProversComment(sink,func()(string,bool){return strings.Repeat("-",60),true},w.prefix.comments){return nil,false}
 // Original allProvers receiver before independent Config nested object
 // and afterPrelude getter, same retained source Option for both provers.
 sink,k=w.prefix.allProvers(v);if !k||sink==nil{return nil,false}
 module,k:=sourceConfigSaturationModule(w.prefix.config,w.saturation);if !k{return nil,false};timeout,k:=sourceConfigAfterPrelude(module);if !k||!sourceAllProversSaturate(sink,timeout,w){return nil,false}
 return &sourceMainCompletePreamble{program:program,data:data},true
}
