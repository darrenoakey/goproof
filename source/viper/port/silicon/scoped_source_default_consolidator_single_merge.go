// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// StateConsolidator.scala184–225 and SingleMergeRecord actual empty
// singleMerge selected List dest and List/Vector newChunks.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceEmptyChunkSeq struct{list sourcewriterlist.List[Chunk];vector sourcewritervec.SourceWriterEffectVector[Chunk]}
func(s sourceEmptyChunkSeq)known()bool{return s.list.Known()!=s.vector.Known()&&((s.list.Known()&&s.list.IsEmpty())||(s.vector.Known()&&s.vector.Len()==0))}
type sourceEmptySingleMergeRecordOwner struct{self *SingleMergeRecord;dest,newChunks sourceEmptyChunkSeq;assumptions *sourceBuiltinOrderedSet[Term]}
func sourceEmptySingleMergeRecordKnown(x *SingleMergeRecord)bool{
 if x==nil||x.Self()!=x||x.sourceEmptyMerge==nil{return false};o:=x.sourceEmptyMerge
 return o.self==x&&o.dest.known()&&o.newChunks.known()&&o.assumptions.known()&&x.destChunks.IsEmpty()&&x.newChunks.IsEmpty()&&x.value==nil&&x.state==nil&&x.pcs==nil
}
func(x *SingleMergeRecord)requireOrdinaryEmptySingleMerge(){if x.sourceEmptyMerge!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SingleMergeRecord raw representation held"})}}
func sourceNewEmptySingleMergeRecord(dest,newChunks sourceEmptyChunkSeq,p *LayeredPathConditionStack)(*SingleMergeRecord,bool){
 if !dest.known()||!newChunks.known()||!sourcePathStackKnown(p){return nil,false}
 x:=&SingleMergeRecord{};x.InitSymbolicRecordBase(x)
 // Original null value/state and actual constructor p.assumptions.
 a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false}
 o:=&sourceEmptySingleMergeRecordOwner{self:x,dest:dest,newChunks:newChunks,assumptions:a};x.sourceEmptyMerge=o
 return x,sourceEmptySingleMergeRecordKnown(x)
}
type sourceDefaultSingleMergeWitness struct{
 self *sourceDefaultSingleMergeWitness
 owner *DefaultStateConsolidator
 terms *sourceBuiltinOrderedWitness[Term]
 recordClass,seqModule,seqVarargs func()bool
 log func(Verifier)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*SingleMergeRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
}
func(w *sourceDefaultSingleMergeWitness)known(x *DefaultStateConsolidator)bool{return w!=nil&&w.self==w&&w.owner==x&&sourceDefaultConsolidatorKnown(x)&&w.terms.known()&&w.recordClass!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil}
func sourceDefaultSingleMergeLog(v Verifier,base *sourceBaseVerifierOwner,w *sourceDefaultSingleMergeWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(v);if !k||l==nil||!base.symbEx.Known()||base.symbEx.IsEmpty(){return nil,false};return l,l==base.symbEx.Get()
}
type sourceEmptySingleMergeResult struct{recorder FunctionRecorder;merged,newChunks sourceEmptyChunkSeq;snapEqs *sourceBuiltinOrderedSet[Term]}
func sourceConsolidationRecorderKnown(fr FunctionRecorder)bool{
 switch x:=fr.(type){case *NoopFunctionRecorderT:return sourceNoopRecorderKnown(x);case *ActualFunctionRecorder:return sourceActualRecorderKnown(x)}
 return false
}
func sourceDefaultSingleMergeEmpty(x *DefaultStateConsolidator,fr FunctionRecorder,s *State,dest,newChunks sourceEmptyChunkSeq,qvars sourcewriterlist.List[*Var],v Verifier,infos *NoopAnalysisInfosT,w *sourceDefaultSingleMergeWitness)(*sourceEmptySingleMergeResult,bool){
 base,k:=sourceConsolidatorBase(v,s);if !k||!w.known(x)||x.sourceDefault.base!=base||!sourceConsolidationRecorderKnown(fr)||!dest.known()||!newChunks.known()||!qvars.Known()||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return nil,false}
 // Original class before dest/newChunks and actual decider.pcs.
 if !w.recordClass(){return nil,false}
 d,k:=v.Decider().(*DefaultDeciderT);if !k||d!=base.decider{return nil,false}
 path,k:=d.Pcs().(*LayeredPathConditionStack);if !k||!sourcePathStackKnown(path)||path.sourceStack.w.layer.terms!=w.terms{return nil,false}
 record,k:=sourceNewEmptySingleMergeRecord(dest,newChunks,path);if !k{return nil,false}
 log,k:=sourceDefaultSingleMergeLog(v,base,w);if !k{return nil,false};id,k:=w.open(log,record);if !k{return nil,false}
 // Original initial fresh Tuple4, independent Seq[Chunk]() then
 // InsertionOrderedSet[Term]() exact canonical owner.
 if !w.seqModule()||!w.seqVarargs(){return nil,false}
 empty:=sourceEmptyChunkSeq{list:sourcewriterlist.Nil[Chunk]()}
 snaps,k:=sourceBuiltinOrderedEmpty(w.terms);if !k{return nil,false}
 result:=&sourceEmptySingleMergeResult{recorder:fr,merged:dest,newChunks:empty,snapEqs:snaps}
 // Original newChunks.foldLeft initial, concrete empty Vector/List:
 // no callback, canonical empty iterator. Independent log close.
 if newChunks.list.Known(){it,k:=sourcewriterlist.NewSourceListIterator(newChunks.list);if !k{return nil,false};more,k:=it.HasNext();if !k||more{return nil,false}
 }else{it,k:=sourcewritervec.NewSourceFittingVectorIterator(newChunks.vector);if !k{return nil,false};more,k:=it.HasNext();if !k||more{return nil,false}}
 log,k=sourceDefaultSingleMergeLog(v,base,w);if !k||!w.close(log,id){return nil,false}
 return result,true
}
