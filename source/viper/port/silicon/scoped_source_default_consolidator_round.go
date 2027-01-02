// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original StateConsolidator.scala83–111 selected empty one heap round.
// Heap properties and outer fold completion remain separate.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceDefaultConsolidationRoundWitness struct{
 self *sourceDefaultConsolidationRoundWitness
 root *sourceDefaultConsolidationWitness
 merge *sourceDefaultSingleMergeWitness
 qvars *sourceConsolidationQVarsWitness
}
func(w *sourceDefaultConsolidationRoundWitness)known(p *sourceDefaultConsolidationPending)bool{
 return w!=nil&&w.self==w&&p!=nil&&p.self==p&&w.root==p.w&&p.w.known(p.x)&&w.merge.known(p.x)&&w.qvars.known()
}
type sourceDefaultConsolidationRoundPending struct{
 self *sourceDefaultConsolidationRoundPending
 parent *sourceDefaultConsolidationPending
 w *sourceDefaultConsolidationRoundWitness
 accumulated *sourceConsolidationFoldPair
 heap *ListBackedHeap
 recorder FunctionRecorder
 merged,dest,newChunks sourceEmptyChunkSeq
 fixedPointRound int32
}
func sourceDefaultConsolidationEmptyRound(p *sourceDefaultConsolidationPending,acc *sourceConsolidationFoldPair,h *ListBackedHeap,w *sourceDefaultConsolidationRoundWitness)(*sourceDefaultConsolidationRoundPending,bool){
 if !w.known(p)||acc==nil||!sourceConsolidationRecorderKnown(acc.recorder)||!acc.heaps.Known()||!sourceStateHeapKnown(h)||h.sourceHeap.chunks.Len()!=0{return nil,false}
 // Original continue=false, independent Nil merged/dest, h.values.toSeq
 // actual Vector0 identity, recorder=fr and fixedPointRound=0.
 merged:=sourceEmptyChunkSeq{list:sourcewriterlist.Nil[Chunk]()}
 dest:=sourceEmptyChunkSeq{list:sourcewriterlist.Nil[Chunk]()}
 newChunks:=sourceEmptyChunkSeq{vector:h.sourceHeap.chunks}
 fr:=acc.recorder
 var round int32
 // Original do-while first Round record then original actual log.
 if !p.w.recordClass(){return nil,false}
 d,k:=p.v.Decider().(*DefaultDeciderT);if !k||d!=p.base.decider{return nil,false}
 pcs,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return nil,false}
 record,k:=sourceNewSelectedCommentRecord("Round 0",p.s,pcs);if !k{return nil,false}
 log,k:=sourceDefaultConsolidationLog(p.v,p.base,p.w);if !k{return nil,false};id,k:=p.w.open(log,record);if !k{return nil,false}
 // Original private singleMerge receiver and args fr,s,dest,new
 // then complete qvars before independent v/analysisInfos.
 qvars,k:=sourceConsolidationQVars(p.s,w.qvars);if !k{return nil,false}
 result,k:=sourceDefaultSingleMergeEmpty(p.x,fr,p.s,dest,newChunks,qvars,p.v,p.infos,w.merge);if !k{return nil,false}
 // Original destructured Tuple4, then actual snapEqs.foreach;
 // selected empty set no callback (no debug option/prover demand).
 if !result.snapEqs.foreach(func(Term)bool{return false}){return nil,false}
 fr=result.recorder;merged=result.merged
 dest=sourceEmptyChunkSeq{list:sourcewriterlist.Nil[Chunk]()}
 newChunks=merged
 more:=result.snapEqs.elements.size!=0
 log,k=sourceDefaultConsolidationLog(p.v,p.base,p.w);if !k||!p.w.close(log,id){return nil,false}
 round++
 if more{return nil,false}
 out:=&sourceDefaultConsolidationRoundPending{parent:p,w:w,accumulated:acc,heap:h,recorder:fr,merged:merged,dest:dest,newChunks:newChunks,fixedPointRound:round};out.self=out
 return out,true
}
