// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Decider.scala312,480–506 actual selected non-known proverAssert,
// no-op member logger, original stock Z3 push/pop source effect.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption")
type sourceDeciderProverAssertWitness struct{
 self *sourceDeciderProverAssertWitness
 assert *sourceDeciderAssertWitness
 recordClass func()bool
 open func(MemberSymbExLogger,*ProverAssertRecord)(int32,bool)
 analyzeInfeasiblePaths func(*Config)(bool,bool)
 noopLogger func(*NoopMemberSymbExLogT)bool
 setQuery func(MemberSymbExLogger,Term)bool
}
func(w *sourceDeciderProverAssertWitness)known(d *DefaultDeciderT,a *sourceDeciderAssertWitness)bool{
 return w!=nil&&w.self==w&&w.assert==a&&a.prover==w&&a.known(d)&&w.recordClass!=nil&&w.open!=nil&&w.analyzeInfeasiblePaths!=nil&&w.noopLogger!=nil&&w.setQuery!=nil
}
func sourceDeciderProverAssertPath(d *DefaultDeciderT,w *sourceDeciderProverAssertWitness)(bool,bool){
 // Original current config first, && short-circuit no pcs getter
 // when analyzeInfeasiblePaths is false.
 c,k:=w.assert.config();if !k||c==nil||c!=w.assert.assume.path.configOwner{return false,false}
 enabled,k:=w.analyzeInfeasiblePaths(c);if !k||!enabled{return false,k}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return false,false}
 return sourcePathStackMarkedInfeasible(pcs)
}
func sourceDeciderAssertInternal(d *DefaultDeciderT,t Term,timeout sourceoption.Option[int32],a *sourceDeciderAssertWitness)(*sourceDeciderAssertPair,bool){
 w:=a.prover;if !w.known(d,a)||!sourcePathNonGlobalTermKnown(t)||!timeout.Known(){return nil,false}
 // Original proverAssert new class, actual primary args/log receiver.
 if !w.recordClass(){return nil,false};record,k:=sourceNewProverAssertRecord(t,timeout);if !k{return nil,false}
 log,k:=sourceDeciderAssumeLog(d,a.assume);if !k{return nil,false};id,k:=w.open(log,record);if !k{return nil,false}
 result,k:=sourceDeciderProverAssertPath(d,w);if !k{return nil,false}
 // Original isPathMarkedInfeasible || invokeProver. The original
 // by-name prover.assert receiver/arguments are unforced on true.
 if !result{
  prover,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||prover!=d.sourceDecider.prover{return nil,false}
  ops,k:=sourceZ3BoundOperations(prover);if !k{return nil,false}
  result,k=sourceZ3ProverAssert(prover,t,timeout,ops);if !k{return nil,false}
 }
 // Original independent symbExLog.whenEnabled: actual only retained
 // NoopMemberSymbExLog override, deferred statistics body unforced.
 log,k=sourceDeciderAssumeLog(d,a.assume);if !k{return nil,false}
 noop,k:=log.(*NoopMemberSymbExLogT);if !k||noop!=NoopMemberSymbExLog||!w.noopLogger(noop){return nil,false}
 noop.WhenEnabled(func(){panic(silver.SourceAnnotationInfoUnavailable{Stage:"positive ProverAssert statistics held"})})
 log,k=sourceDeciderAssumeLog(d,a.assume);if !k||!a.assume.close(log,id){return nil,false}
 // Original deciderAssertInternal fresh (proverAssert result,None).
 return &sourceDeciderAssertPair{success:result,node:sourceoption.None[int32]()},true
}
