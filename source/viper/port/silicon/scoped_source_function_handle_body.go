// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala207–223 selected actual positive body
// branch of same original handleFunction.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewritervec")
type sourceFunctionHandleBodyWitness struct{
 self *sourceFunctionHandleBodyWitness
 root *sourceFunctionHandleAbstractWitness
 prefix *sourceFunctionBodyPrefixWitness
 fold *sourceFunctionBodyFoldWitness
 advance *sourceFunctionBodyAdvanceWitness
 define *sourceFunctionDefinitionalWitness
 propagation *sourceFunctionBodyPropagationWitness
}
func(w *sourceFunctionHandleBodyWitness)known(x *DefaultFunctionsSupporterT,root *sourceFunctionHandleAbstractWitness)bool{
 return w!=nil&&w.self==w&&w.root==root&&root.body==w&&w.prefix.known(x)&&w.prefix.wrapper==root.wrapper&&w.fold!=nil&&w.fold.self==w.fold&&w.fold.local!=nil&&w.fold.local.prefix==w.prefix&&w.advance.known()&&w.advance.symbols==root.symbols&&w.define!=nil&&w.propagation!=nil&&w.propagation.define==w.define
}
func sourceFunctionHandleBody(x *DefaultFunctionsSupporterT,f *silver.Function,data *FunctionData,result1 VerificationResult,phase1 sourcewritervec.SourceWriterEffectVector[*Phase1Data],root *sourceFunctionHandleAbstractWitness,w *sourceFunctionHandleBodyWitness)(VerificationResult,bool){
 if !w.known(x,root)||!sourceFunctionDataPhaseOneKnown(data)||data.programFunction!=f||!phase1.Known()||phase1.Len()!=1{return nil,false}
 // Original verify(function,phase1data), actual prefix, fold/local
 // and independent data.advancePhase before returning result2.
 p,k:=sourceFunctionBodyBeforeFold(x,f,w.prefix);if !k||p.data!=data{return nil,false}
 pending,k:=sourceFunctionBodyFold(p,phase1,w.fold);if !k{return nil,false}
 result2,k:=sourceFunctionBodyComplete(pending,w.advance);if !k||!sourceFunctionDataPhaseTwoKnown(data){return nil,false}
 // Original result2 type match, fatal append or independent
 // definitionalAxiomWithInfo.toSeq and bodyPreconditionPropagation.
 if fatal,isFatal:=result2.(FatalResult);isFatal{
  a:=data.sourceFunctionPrefix.axioms
  before:=a.verificationFailures;a.verificationFailures,k=sourcewritervec.AppendOne(before,fatal);if !k{return nil,false}
 }else{
  if !w.define.known(data)||!w.propagation.known(data){return nil,false}
  defining,k:=sourceFunctionDataDefinitional(data,w.define);if !k{return nil,false}
  seq,k:=sourceAxiomOptionToSeq(defining,w.propagation.toSeq);if !k||!sourceFunctionEmitAxiomList(x,seq,root.emit){return nil,false}
  propagation,k:=sourceFunctionDataBodyPropagation(data,w.propagation);if !k||!sourceFunctionEmitAxiomList(x,propagation,root.emit){return nil,false}
 }
 // Original result1 && result2, already computed result2 retained
 // as by-name argument; no duplicated verification.
 return sourceSiliconResultAnd(result1,func()(VerificationResult,bool){return result2,true})
}
