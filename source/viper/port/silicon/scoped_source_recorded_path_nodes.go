// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PathConditions.scala137–140,222,349–353,526–527.
// Actual lazy node-id lists, selected dependency-analysis false and
// empty branch/assumption layers. Positive mapped tuples held.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceRecordedNodeWitness struct{
 self *sourceRecordedNodeWitness
 recorded *DefaultRecordedPathConditions
 verifierConfig func()(*Config,bool)
 dependencyEnabled func(*Config)(bool,bool)
}
func(w *sourceRecordedNodeWitness)known(r *DefaultRecordedPathConditions)bool{return w!=nil&&w.self==w&&w.recorded==r&&sourceRecordedPathKnown(r)&&w.verifierConfig!=nil&&w.dependencyEnabled!=nil}
func sourceRecordedSelectedLayerNodes(layer *PathConditionStackLayer,w *sourceRecordedNodeWitness)(sourcewritervec.SourceWriterEffectVector[*sourcePathAssumptionNode],bool){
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
 // Actual cached concat.hasNext chooses prefix until exhausted;
 // mapped next consumes the retained iterator before fresh tuple.
 add:=func(it *sourceBuiltinOrderedIterator[Term])bool{
  for{more,k:=it.hasNext();if !k{return false};if !more{return true};term,k:=it.next();if !k||!sourcePathNonGlobalTermKnown(term){return false};pair:=&sourcePathAssumptionNode{assumption:term,nodeID:sourceoption.None[int32]()};if !b.AddOne(pair){return false}}
 }
 // Selected global empty; actual initial prefix iterator demand remains.
 more,k:=left.hasNext();if !k||more{return no,false}
 right,k:=layer.sourceLayer.nonGlobal.iterator();if !k||!add(right){return no,false}
 return b.Result()
}
func sourceRecordedAssumptionNodes(r *DefaultRecordedPathConditions,w *sourceRecordedNodeWitness)(sourcewriterlist.List[*sourcePathAssumptionNode],bool){
 var no sourcewriterlist.List[*sourcePathAssumptionNode];if !w.known(r){return no,false};o:=r.sourceRecorded
 // Same original Lazy, selected empty projection cannot attest an
 // earlier cached native result; original source list retained separately.
 raw,k:=r.assumptionsWithNodeIds.GetQualified(func()(any,bool){
  list,k:=sourcewriterlist.FlatMapSeqIteratorQualified(o.from,func(layer *PathConditionStackLayer)(sourcewriterlist.List[*sourcePathAssumptionNode],sourcewritervec.SourceWriterEffectVector[*sourcePathAssumptionNode],bool){
   v,k:=sourceRecordedSelectedLayerNodes(layer,w);return sourcewriterlist.List[*sourcePathAssumptionNode]{},v,k
  });if !k{return nil,false};o.assumptionNodes=list;return list,true
 },func(v any)bool{l,k:=v.(sourcewriterlist.List[*sourcePathAssumptionNode]);if !k||!l.Known()||!o.assumptionNodes.Known(){return false};same,k:=sourcewriterlist.Same(l,o.assumptionNodes);return k&&same})
 if !k{return no,false};list,k:=raw.(sourcewriterlist.List[*sourcePathAssumptionNode]);return list,k&&list.Known()
}
func sourceRecordedBranchNodes(r *DefaultRecordedPathConditions,w *sourceRecordedNodeWitness)(sourcewriterlist.List[*sourcePathAssumptionNode],bool){
 var no sourcewriterlist.List[*sourcePathAssumptionNode];if !w.known(r){return no,false};o:=r.sourceRecorded
 raw,k:=r.branchConditionsWithNodeIds.GetQualified(func()(any,bool){
  list,k:=sourcewriterlist.FlatMapActualOption(o.from,func(layer *PathConditionStackLayer)(sourceoption.Option[*sourcePathAssumptionNode],bool){
   // Original branchCondition.map((_, branchNodeId)); None branch
   // does not demand branchNodeId or allocate a tuple.
   if !sourcePathLayerKnown(layer){return sourceoption.Option[*sourcePathAssumptionNode]{},false}
   branch:=layer.sourceLayer.branch
   if branch.IsEmpty(){return sourceoption.None[*sourcePathAssumptionNode](),true}
   term:=branch.Get();node:=layer.sourceLayer.branchNodeID
   if !sourcePathNonGlobalTermKnown(term)||!node.Known()||!node.IsEmpty(){return sourceoption.Option[*sourcePathAssumptionNode]{},false}
   return sourceoption.Some(&sourcePathAssumptionNode{assumption:term,nodeID:node}),true
  });if !k{return nil,false};o.branchNodes=list;return list,true
 },func(v any)bool{l,k:=v.(sourcewriterlist.List[*sourcePathAssumptionNode]);if !k||!l.Known()||!o.branchNodes.Known(){return false};same,k:=sourcewriterlist.Same(l,o.branchNodes);return k&&same})
 if !k{return no,false};list,k:=raw.(sourcewriterlist.List[*sourcePathAssumptionNode]);return list,k&&list.Known()
}
