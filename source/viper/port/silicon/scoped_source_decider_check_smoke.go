// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ProverStdIO.scala375–388 and Decider.scala424–434
// actual check and smoke on same source retained stock Z3 owner.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceZ3CheckWitness struct{
 self *sourceZ3CheckWitness
 prover *Z3ProverStdIOImpl
 ops *sourceZ3OperationEffects
 resultModule func(string,Result)bool
}
func(w *sourceZ3CheckWitness)known(x *Z3ProverStdIOImpl)bool{if w==nil||w.self!=w||w.prover!=x||w.resultModule==nil{return false};ops,k:=sourceZ3BoundOperations(x);return k&&ops==w.ops}
func sourceZ3Check(x *Z3ProverStdIOImpl,timeout sourceoption.Option[int32],w *sourceZ3CheckWitness)(Result,bool){
 if !w.known(x)||!timeout.Known(){return nil,false}
 run,k:=sourceZ3OperationsInputs(x,w.ops);if !k||!sourceZ3SetTimeout(run,timeout,w.ops)||!sourceZ3WriteLine(run,"(check-sat)",w.ops){return nil,false}
 answer,k:=sourceZ3ReadLine(run,w.ops);if !k{return nil,false}
 var result Result
 switch answer{case "sat":result=Sat;case "unsat":result=Unsat;case "unknown":result=Unknown;default:return nil,false}
 // Original result branch singleton, then independently stable Unsat
 // for result == Unsat. All actual module demands retained.
 if !w.resultModule(answer,result)||!w.resultModule("unsat",Unsat){return nil,false}
 if result==Unsat&&!sourceZ3OnUnsat(run,w.ops){return nil,false}
 return result,true
}
type sourceDeciderSmokeWitness struct{
 self *sourceDeciderSmokeWitness
 decider *DefaultDeciderT
 config func()(*Config,bool)
 assertTimeout,checkTimeout func(*Config)(sourceoption.Option[int32],bool)
 check *sourceZ3CheckWitness
}
func(w *sourceDeciderSmokeWitness)known(d *DefaultDeciderT)bool{return w!=nil&&w.self==w&&w.decider==d&&sourceDefaultDeciderKnown(d)&&w.config!=nil&&w.assertTimeout!=nil&&w.checkTimeout!=nil&&w.check!=nil}
func sourceDeciderCheckSmoke(d *DefaultDeciderT,infos *NoopAnalysisInfosT,isAssert bool,w *sourceDeciderSmokeWitness)(bool,bool){
 if !w.known(d)||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return false,false}
 // Original isAssert branch config and independent selected Option.
 v,k:=d.sourceDecider.witness.provider.self_.(*WorkerVerifierImpl);if !k||!sourceWorkerVerifierKnown(&v.WorkerVerifierBase){return false,false}
 cfg,k:=w.config();if !k||cfg==nil||cfg!=v.sourceBase.config{return false,false}
 var timeout sourceoption.Option[int32]
 if isAssert{timeout,k=w.assertTimeout(cfg)}else{timeout,k=w.checkTimeout(cfg)}
 if !k||!timeout.Known(){return false,false}
 // Original prover receiver then actual check and independent Unsat
 // singleton comparison after result.
 p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||p!=d.sourceDecider.prover{return false,false}
 result,k:=sourceZ3Check(p,timeout,w.check);if !k||!w.check.resultModule("unsat",Unsat){return false,false}
 unsat:=result==Unsat
 if unsat{
  // Original independent pcs then layers.head.markPathInfeasible(true).
  pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k||!sourcePathStackKnown(pcs){return false,false}
  layer:=sourcewriterlist.Head(pcs.sourceStack.layers);if !sourcePathLayerKnown(layer){return false,false}
  layer.sourceLayer.infeasible=true
 }
 return unsat,true
}
