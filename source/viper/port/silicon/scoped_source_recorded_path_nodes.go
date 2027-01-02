// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PathConditions.scala137–140,222,349–353,526–527.
// Actual lazy node-id lists, selected dependency-analysis false and
// empty branch/assumption layers. Positive mapped tuples held.
package silicon
import("gobra-direct/viper/rt";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceRecordedNodeWitness struct{
 self *sourceRecordedNodeWitness
 recorded *DefaultRecordedPathConditions
 verifierConfig func()(*Config,bool)
 dependencyEnabled func(*Config)(bool,bool)
}
func(w *sourceRecordedNodeWitness)known(r *DefaultRecordedPathConditions)bool{return w!=nil&&w.self==w&&w.recorded==r&&sourceRecordedPathKnown(r)&&w.verifierConfig!=nil&&w.dependencyEnabled!=nil}
func sourceRecordedEmptyLayerNodes(layer *PathConditionStackLayer,w *sourceRecordedNodeWitness)(sourcewritervec.SourceWriterEffectVector[*sourcePathAssumptionNode],bool){
 var no sourcewritervec.SourceWriterEffectVector[*sourcePathAssumptionNode];if !sourcePathLayerKnown(layer){return no,false}
 // Original recordsNodeIds independent config getter at each layer.
 c,k:=w.verifierConfig();if !k||c==nil{return no,false};enabled,k:=w.dependencyEnabled(c);if !k||enabled{return no,false}
 // Original global.iterator ++ by-name nonGlobal.iterator, then
 // map and toVector; selected empty actual concat iterator.
 left,k:=layer.sourceLayer.global.iterator();if !k{return no,false}
 // Vector.from unknown-size mapped concat allocates builder before
 // first hasNext. Physical wrapper identities held.
 if !w.recorded.sourceRecorded.w.vectorModule(){return no,false}
 empty:=sourcewritervec.EmptySourceVector[*sourcePathAssumptionNode]()
 b,k:=sourcewritervec.NewSourceFittingVectorBuilder[*sourcePathAssumptionNode,*sourcePathAssumptionNode](empty);if !k{return no,false}
 more,k:=left.hasNext();if !k||more{return no,false}
 // Deferred right iterator only after left exhaustion.
 right,k:=layer.sourceLayer.nonGlobal.iterator();if !k{return no,false};more,k=right.hasNext();if !k||more{return no,false}
 return b.Result()
}
func sourceRecordedAssumptionNodes(r *DefaultRecordedPathConditions,w *sourceRecordedNodeWitness)(sourcewriterlist.List[*sourcePathAssumptionNode],bool){
 var no sourcewriterlist.List[*sourcePathAssumptionNode];if !w.known(r){return no,false};o:=r.sourceRecorded
 // Same original Lazy, selected empty projection cannot attest an
 // earlier cached native result; original source list retained separately.
 _,k:=r.assumptionsWithNodeIds.GetQualified(func()([]rt.Tuple2[Term,rt.Option[int]],bool){
  list,k:=sourcewriterlist.FlatMapSeqIteratorQualified(o.from,func(layer *PathConditionStackLayer)(sourcewriterlist.List[*sourcePathAssumptionNode],sourcewritervec.SourceWriterEffectVector[*sourcePathAssumptionNode],bool){
   v,k:=sourceRecordedEmptyLayerNodes(layer,w);return sourcewriterlist.List[*sourcePathAssumptionNode]{},v,k
  });if !k||!list.IsEmpty(){return nil,false};o.assumptionNodes=list;return nil,true
 },func(v []rt.Tuple2[Term,rt.Option[int]])bool{return len(v)==0&&o.assumptionNodes.Known()&&o.assumptionNodes.IsEmpty()})
 return o.assumptionNodes,k
}
func sourceRecordedBranchNodes(r *DefaultRecordedPathConditions,w *sourceRecordedNodeWitness)(sourcewriterlist.List[*sourcePathAssumptionNode],bool){
 var no sourcewriterlist.List[*sourcePathAssumptionNode];if !w.known(r){return no,false};o:=r.sourceRecorded
 _,k:=r.branchConditionsWithNodeIds.GetQualified(func()([]rt.Tuple2[Term,rt.Option[int]],bool){
  list,k:=sourcewriterlist.FlatMapActualOption(o.from,func(layer *PathConditionStackLayer)(sourceoption.Option[*sourcePathAssumptionNode],bool){
   // Original branchCondition.map((_, branchNodeId)); None branch
   // does not demand branchNodeId or allocate a tuple.
   if !sourcePathLayerKnown(layer)||!layer.sourceLayer.branch.IsEmpty(){return sourceoption.None[*sourcePathAssumptionNode](),false}
   return sourceoption.None[*sourcePathAssumptionNode](),true
  });if !k||!list.IsEmpty(){return nil,false};o.branchNodes=list;return nil,true
 },func(v []rt.Tuple2[Term,rt.Option[int]])bool{return len(v)==0&&o.branchNodes.Known()&&o.branchNodes.IsEmpty()})
 return o.branchNodes,k
}
