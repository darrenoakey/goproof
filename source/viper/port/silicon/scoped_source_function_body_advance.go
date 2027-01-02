// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala194–200 original second advance after singleton
// retained recorder and independent phase1 Seq() additional declarations.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceFunctionBodyAdvanceWitness struct{
 self *sourceFunctionBodyAdvanceWitness
 symbols *sourceRecorderMergeSymbolWitness
 predef,seqModule,seqVarargs func()bool
}
func(w *sourceFunctionBodyAdvanceWitness)known()bool{return w!=nil&&w.self==w&&w.symbols.known()&&w.predef!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil}
func sourceFunctionDataPhaseTwoKnown(x *FunctionData)bool{
 if x==nil||x.sourceFunctionPrefix==nil{return false}
 o:=x.sourceFunctionPrefix;a:=o.axioms
 if o.self!=x||a==nil||a.self!=a||a.prefix!=o||!a.effects.known(o)||a.phase!=2||x.phase!=2||!sourceFunctionDataMetadataKnown(o)||!sourceFunctionDataApplicationsKnown(o)||a.limitedWithInfo==nil||a.triggerWithInfo==nil||a.limitedWithInfo.term!=a.limited||a.triggerWithInfo.term!=a.trigger||!sourceQuantificationKnown(a.limited)||!sourceQuantificationKnown(a.trigger)||!a.verificationFailures.Known(){return false}
 known:=func(p *sourceRecorderHandlerMergePending)bool{return p!=nil&&p.self==p&&p.owner==x.FunctionRecorderHandlerBase.sourceRecorderHandler&&p.owner!=nil&&p.owner.base==&x.FunctionRecorderHandlerBase&&p.owner.mergeStarted&&p.symbolsStarted&&p.symbolsComplete&&sourceActualRecorderKnown(p.recorder)&&p.recorder.sourceActualRecorder.data.data==x}
 return known(a.firstAdvance)&&known(a.secondAdvance)&&a.firstAdvance!=a.secondAdvance
}
func sourceFunctionDataAdvanceSecond(data *FunctionData,recorders sourcewritervec.SourceWriterEffectVector[FunctionRecorder],w *sourceFunctionBodyAdvanceWitness)bool{
 if !sourceFunctionDataPhaseOneKnown(data)||!recorders.Known()||recorders.Len()!=1||!w.known()||!w.predef(){return false}
 a:=data.sourceFunctionPrefix.axioms
 if a.phase<0||a.phase>1||a.phase!=1||a.secondAdvance!=nil{return false}
 // Original phase1 independent Seq() factory, not encoding method.
 if !w.seqModule()||!w.seqVarargs(){return false}
 additional:=sourcewriterlist.Nil[Decl]()
 p,k:=sourceRecorderHandlerMergeSingleton(data,recorders);if !k{return false}
 if !sourceRecorderMergeSymbols(p,additional,w.symbols)||!p.symbolsComplete{return false}
 a.secondAdvance=p;a.phase=int32(uint32(a.phase)+1);data.phase=int(a.phase)
 return sourceFunctionDataPhaseTwoKnown(data)
}
func sourceFunctionBodyComplete(p *sourceFunctionBodyPendingAdvance,w *sourceFunctionBodyAdvanceWitness)(VerificationResult,bool){
 if p==nil||p.self!=p||p.advanceStarted||!p.prefix.known()||p.result==nil||!w.known(){return nil,false}
 if _,k:=sourceSiliconResultFields(p.result);!k{return nil,false}
 p.advanceStarted=true
 if !sourceFunctionDataAdvanceSecond(p.prefix.data,p.prefix.recorders,w){return nil,false}
 return p.result,true
}
