// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala268–291,374–385 selected empty contract post axioms.
// Retain the same original two lazy cells, not a second source cache.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")

func sourceFunctionDataPhaseOneKnown(x *FunctionData)bool{
 if x==nil||x.sourceFunctionPrefix==nil{return false}
 o:=x.sourceFunctionPrefix;a:=o.axioms
 if o.self!=x||a==nil||a.self!=a||a.prefix!=o||!a.effects.known(o)||a.phase!=1||x.phase!=1||!sourceFunctionDataMetadataKnown(o)||!sourceFunctionDataApplicationsKnown(o){return false}
 p:=a.firstAdvance
 return p!=nil&&p.self==p&&p.owner==x.FunctionRecorderHandlerBase.sourceRecorderHandler&&p.owner!=nil&&p.owner.base==&x.FunctionRecorderHandlerBase&&p.owner.mergeStarted&&p.symbolsStarted&&p.symbolsComplete&&sourceActualRecorderKnown(p.recorder)&&p.recorder.sourceActualRecorder.data.data==x&&a.limitedWithInfo!=nil&&a.triggerWithInfo!=nil&&a.limitedWithInfo.term==a.limited&&a.triggerWithInfo.term==a.trigger&&sourceQuantificationKnown(a.limited)&&sourceQuantificationKnown(a.trigger)
}
func sourceFunctionDataEmptyPostAxiom(x *FunctionData,propagation bool,seqModule,seqVarargs func()bool)(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]
 if !sourceFunctionDataPhaseOneKnown(x)||seqModule==nil||seqVarargs==nil{return no,false}
 init:=func()(any,bool){
  // Original postAxiomWithInfo asserts phase == 1; propagation
  // independently captures preconditionFunctionApplication first.
  if propagation{pre:=x.sourceFunctionPrefix.applications.precondition;if !sourceAppKnown(pre){return nil,false}}else if x.sourceFunctionPrefix.axioms.phase!=1{return nil,false}
  posts,k:=silver.ScopedSourceSiliconFunctionContractList(x.programFunction,true)
  if !k||!posts.IsEmpty(){return nil,false}
  // Original selected Seq.empty / Seq() actual companion occurrence.
  if !seqModule(){return nil,false};if propagation&&!seqVarargs(){return nil,false};return sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair](),true
 }
 admit:=func(v any)bool{l,k:=v.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return k&&l.Known()&&l.IsEmpty()}
 cell:=&x.postAxiomWithInfo;if propagation{cell=&x.postPreconditionPropagationAxiomWithInfo}
 raw,k:=cell.GetQualified(init,admit);if !k{return no,false}
 l,k:=raw.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return l,k&&l.Known()&&l.IsEmpty()
}
