// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Decider.scala454–480 actual selected known-true assertion branch.
package silicon
import "gobra-direct/viper/deps/sourceoption"
type sourceDeciderAssertWitness struct{
 self *sourceDeciderAssertWitness
 assume *sourceDeciderAssumeWitness
 config func()(*Config,bool)
 timeout func(*Config)(sourceoption.Option[int32],bool)
 isCheckDefault func(*DefaultDeciderT)(bool,bool)
 recordClass func()bool
 open func(MemberSymbExLogger,*DeciderAssertRecord)(int32,bool)
 discardQuery func(MemberSymbExLogger)bool
 prover *sourceDeciderProverAssertWitness
}
func(w *sourceDeciderAssertWitness)known(d *DefaultDeciderT)bool{return w!=nil&&w.self==w&&w.assume.known(d)&&w.config!=nil&&w.timeout!=nil&&w.isCheckDefault!=nil&&w.recordClass!=nil&&w.open!=nil&&w.discardQuery!=nil}
type sourceDeciderAssertPair struct{success bool;node sourceoption.Option[int32]}
func sourceDeciderAssertKnown(d *DefaultDeciderT,t Term,infos *NoopAnalysisInfosT,q func(bool)(VerificationResult,bool),w *sourceDeciderAssertWitness)(VerificationResult,bool){
 if !w.known(d)||!sourcePathNonGlobalTermKnown(t)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness)||q==nil{return nil,false}
 // Original first overload actual Verifier.config.assertTimeout.toOption.
 cfg,k:=w.config();if !k||cfg!=w.assume.path.configOwner{return nil,false}
 timeout,k:=w.timeout(cfg);if !k||!timeout.Known(){return nil,false}
 // Original internal deciderAssert omitted isCheck default after args.
 check,k:=w.isCheckDefault(d);if !k||check||!w.recordClass(){return nil,false}
 record,k:=sourceNewDeciderAssertRecord(t,timeout);if !k{return nil,false}
 log,k:=sourceDeciderAssumeLog(d,w.assume);if !k{return nil,false}
 id,k:=w.open(log,record);if !k{return nil,false}
 known,k:=sourceDeciderAssumeKnownTrue(d,t,w.assume);if !k{return nil,false}
 var pair *sourceDeciderAssertPair
 if known{
  // Original fresh success/None Tuple2, no proverAssertInternal.
  pair=&sourceDeciderAssertPair{success:true,node:sourceoption.None[int32]()}
 }else{
  pair,k=sourceDeciderAssertInternal(d,t,timeout,w);if !k||pair==nil{return nil,false}
 }
 log,k=sourceDeciderAssumeLog(d,w.assume);if !k||!w.assume.close(log,id){return nil,false}
 success:=pair.success
 // Original independent symbExLog discard on success or set
 // actual original term on failure, then Q(success).
 log,k=sourceDeciderAssumeLog(d,w.assume);if !k{return nil,false}
 if success{if !w.discardQuery(log){return nil,false}}else{if w.prover==nil||w.prover.setQuery==nil||!w.prover.setQuery(log,t){return nil,false}}
 return q(success)
}
