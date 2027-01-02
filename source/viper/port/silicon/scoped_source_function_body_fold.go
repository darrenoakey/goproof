// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala286–322 selected singleton Phase1Data
// indexed Seq foldLeft and actual locally wrapper; advancePhase held.
package silicon
import "gobra-direct/viper/deps/sourcewritervec"
type sourceFunctionBodyFoldWitness struct{
 self *sourceFunctionBodyFoldWitness
 local *sourceFunctionBodyLocallyWitness
 // Actual compiler pattern occurrence for retained Phase1Data and
 // its primary source fields, not a fabricated native iterator.
 extract func(*Phase1Data)bool
}
type sourceFunctionBodyPendingAdvance struct{
 self *sourceFunctionBodyPendingAdvance
 prefix *sourceFunctionBodyPrefix
 result VerificationResult
 advanceStarted bool
}
type sourceFunctionFoldPair struct{prior VerificationResult;phase *Phase1Data}
func sourceFunctionBodyFold(o *sourceFunctionBodyPrefix,phase1 sourcewritervec.SourceWriterEffectVector[*Phase1Data],w *sourceFunctionBodyFoldWitness)(*sourceFunctionBodyPendingAdvance,bool){
 if !o.known()||!o.recorders.Known()||o.recorders.Len()!=0||w==nil||w.self!=w||w.local==nil||w.extract==nil||!phase1.Known()||phase1.Len()!=1{return nil,false}
 v,k:=o.supporter.verifier.(*DefaultMainVerifierImpl);if !k||!w.local.known(o,v)||!w.local.local.successModule(){return nil,false}
 var result VerificationResult
 result,k=sourceNewSiliconSuccess();if !k{return nil,false}
 // Actual indexed Seq.foldLeft captures length, then current indexed
 // element and fresh tuple passed to original case lambda.
 n:=phase1.Len()
 for i:=0;i<n;i++{
  pair:=&sourceFunctionFoldPair{prior:result,phase:phase1.At(i)}
  if _,fatal:=pair.prior.(FatalResult);fatal{result=pair.prior;continue}
  if !sourcePhase1DataKnown(pair.phase)||!w.extract(pair.phase){return nil,false}
  p:=pair.phase.sourcePhase1
  if p.sPre.sourceInitialState.args.member.Get()!=o.function||p.sPre.sourceInitialState.functionRecorder.sourceActualRecorder.data.data!=o.data{return nil,false}
  // Original && is by-name; only nonfatal path demands controller
  // then actual sPre/v args and invokes locally.
  result,k=sourceSiliconResultAnd(pair.prior,func()(VerificationResult,bool){
   if !w.local.locallyModule(){return nil,false}
   return sourceExecutionLocally(p.sPre,v,func(s *State,_ *DefaultMainVerifierImpl)(VerificationResult,bool){return sourceFunctionBodyLocalBlock(o,p,s,v,w.local)},w.local.local)
  });if !k{return nil,false}
 }
 // Original advancePhase(recorders) has not yet occurred. No completed
 // body verification result may escape through the actual caller.
 pending:=&sourceFunctionBodyPendingAdvance{prefix:o,result:result};pending.self=pending
 return pending,true
}
