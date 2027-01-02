// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PathConditions.scala316–382,513–534,755–760 selected
// actual RecordedPathConditions eager fields, no debug or branch/assumption
// positive conditionalized inputs. Source collection/effect owners retained.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceRecordedPathWitness struct{
 self *sourceRecordedPathWitness
 class,vectorModule,seqFrom func()bool
 layer *sourcePathLayerWitness
 and *sourceAndListEffects
}
func(w *sourceRecordedPathWitness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.vectorModule!=nil&&w.seqFrom!=nil&&w.layer.known()&&w.and.known()}
type sourceRecordedPathOwner struct{
 self *DefaultRecordedPathConditions;w *sourceRecordedPathWitness
 from sourcewriterlist.List[*PathConditionStackLayer]
 branch sourcewriterlist.List[Term]
 branchExps sourcewriterlist.List[*sourcePathBranchExp]
 assumptions,defining,labels *sourceBuiltinOrderedSet[Term]
 assumptionExps,definingExps *sourceBuiltinOrderedSet[DebugExp]
 declarations *sourceBuiltinOrderedSet[Decl]
 infeasibleNode sourceoption.Option[int32]
 infeasible bool
 conditionalized sourcewritervec.SourceWriterEffectVector[Term]
 branchNodes,assumptionNodes sourcewriterlist.List[*sourcePathAssumptionNode]
}
func sourceRecordedPathKnown(r *DefaultRecordedPathConditions)bool{
 if r==nil||r.sourceRecorded==nil{return false};o:=r.sourceRecorded
 return o.self==r&&o.w.known()&&o.from.Known()&&o.branch.Known()&&o.branchExps.Known()&&o.assumptions.known()&&o.defining.known()&&o.labels.known()&&o.assumptionExps.known()&&o.definingExps.known()&&o.declarations.known()&&o.infeasibleNode.Known()&&o.conditionalized.Known()
}
func(r *DefaultRecordedPathConditions)requireOrdinaryRecordedPath(){if r.sourceRecorded!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source RecordedPathConditions raw projection held"})}}
func sourceRecordedFlatSet[A,B any](l sourcewriterlist.List[A],f func(A)(*sourceBuiltinOrderedSet[B],bool))(sourcewriterlist.List[B],bool){
 return sourcewriterlist.FlatMapActualIterable(l,func(a A)(func()(bool,bool),func()(B,bool),bool){
  s,k:=f(a);if !k||!s.known(){return nil,nil,false};i,k:=s.iterator();if !k{return nil,nil,false};return i.hasNext,i.next,true
 })
}
func sourceRecordedFromList[A any](l sourcewriterlist.List[A],w *sourceBuiltinOrderedWitness[A])(*sourceBuiltinOrderedSet[A],bool){
 if !l.Known(){return nil,false}
 return sourceBuiltinOrderedFromActualIterator(w,func()(func()(bool,bool),func()(A,bool),bool){i,k:=sourcewriterlist.NewSourceListIterator(l);if !k{return nil,nil,false};return i.HasNext,i.Next,true})
}
func sourceRecordedOrderedFlat[A any](l sourcewriterlist.List[*PathConditionStackLayer],w *sourceBuiltinOrderedWitness[A],f func(*PathConditionStackLayer)(*sourceBuiltinOrderedSet[A],bool))(*sourceBuiltinOrderedSet[A],bool){
 // Original InsertionOrderedSet companion receiver before complete List.flatMap.
 if !w.known()||!w.module(){return nil,false};v,k:=sourceRecordedFlatSet(l,f);if !k{return nil,false};return sourceRecordedFromList(v,w)
}
func sourceRecordedOrderedDouble[A any](l sourcewriterlist.List[*PathConditionStackLayer],w *sourceBuiltinOrderedWitness[A],f,g func(*PathConditionStackLayer)(*sourceBuiltinOrderedSet[A],bool))(*sourceBuiltinOrderedSet[A],bool){
 if !w.known()||!w.module(){return nil,false}
 left,k:=sourceRecordedFlatSet(l,f);if !k{return nil,false};right,k:=sourceRecordedFlatSet(l,g);if !k{return nil,false}
 return sourceRecordedFromList(sourcewriterlist.Concat(left,right),w)
}
func sourceRecordedAssumptionExps(l sourcewriterlist.List[*PathConditionStackLayer],w *sourcePathLayerWitness)(*sourceBuiltinOrderedSet[DebugExp],bool){
 if !w.debug.module(){return nil,false}
 global,k:=sourceRecordedFlatSet(l,func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[DebugExp],bool){return x.sourceLayer.globalDebug,true});if !k{return nil,false}
 // Original independent headOption and empty stillOpen guard.
 top:=sourcewriterlist.HeadOption(l);if top.IsDefined()&&!top.Get().sourceLayer.debugStack.IsEmpty(){return nil,false}
 stillOpen,k:=sourceBuiltinOrderedEmpty(w.debug);if !k{return nil,false}
 mapped,k:=sourcewriterlist.MapQualified(l,func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[DebugExp],bool){
  left:=x.sourceLayer.nonGlobalDebug
  // Original openDebugExps(stillOpen) empty-stack branch.
  if !x.sourceLayer.debugStack.IsEmpty()||!stillOpen.known(){return nil,false}
  open,k:=sourceBuiltinOrderedEmpty(w.debug);if !k{return nil,false};return sourceBuiltinOrderedConcat(left,open)
 });if !k{return nil,false}
 nonGlobal,k:=sourceRecordedFlatSet(mapped,func(x *sourceBuiltinOrderedSet[DebugExp])(*sourceBuiltinOrderedSet[DebugExp],bool){return x,x.known()});if !k{return nil,false}
 return sourceRecordedFromList(sourcewriterlist.Concat(global,nonGlobal),w.debug)
}
func sourceRecordedConditionalized(l sourcewriterlist.List[*PathConditionStackLayer],w *sourceRecordedPathWitness)(sourcewritervec.SourceWriterEffectVector[Term],bool){
 var no sourcewritervec.SourceWriterEffectVector[Term]
 if !w.vectorModule(){return no,false};unconditional:=sourcewritervec.EmptySourceVector[Term]()
 if !w.vectorModule(){return no,false};conditional:=sourcewritervec.EmptySourceVector[Term]()
 lhs,k:=sourceBooleanLiteralAccess(true,w.and.bools);if !k{return no,false}
 // Original List.reverseIterator creates reversed List then iterator.
 i,k:=sourcewriterlist.NewSourceListIterator(sourcewriterlist.Reverse(l));if !k{return no,false}
 for{more,k:=i.HasNext();if !k{return no,false};if !more{break};layer,k:=i.Next();if !k{return no,false};o:=layer.sourceLayer
  // Original Vector.appendedAll knownSize=0 retains receiver.
  if !o.global.known()||o.global.elements.size!=0||!o.branch.IsEmpty(){return no,false}
  // Original conditionalTerms receiver then Implies module before
  // And(layer.nonGlobalAssumptions), selected empty ordered iterable.
  module,k:=sourceImpliesModule(w.and.authority.terms.factories);if !k||!sourceSelectedFactoryModule(AndObj,w.and.authority.terms.factories){return no,false}
  if !o.nonGlobal.known(){return no,false}
  terms,k:=sourceBuiltinOrderedToSeq(o.nonGlobal,w.seqFrom);if !k{return no,false}
  and,k:=sourceAndListApply(AndObj,terms,w.and);if !k{return no,false}
  imp,k:=sourceImpliesSelected(module,lhs,and,w.and.authority.terms,w.and.bools);if !k{return no,false}
  conditional,k=sourcewritervec.AppendOne(conditional,imp);if !k{return no,false}
 }
 return sourcewritervec.Concat(unconditional,conditional)
}
func sourceRecordedPathAfter(x *LayeredPathConditionStack,mark int32,w *sourceRecordedPathWitness)(*DefaultRecordedPathConditions,bool){
 if !sourcePathStackKnown(x)||!w.known()||x.sourceStack.w.layer!=w.layer{return nil,false}
 o:=x.sourceStack
 // Original afterLength, actual map.apply then List.take then constructor.
 n:=o.layers.Len();if int(int32(n))!=n{return nil,false};target,k:=o.markToLength.Apply(mark);if !k{return nil,false}
 count:=int32(n)-target;if count<0{return nil,false};from:=sourcewriterlist.Take(o.layers,int(count))
 if !w.class(){return nil,false}
 if !sourcewriterlist.Forall(from,sourcePathLayerKnown){return nil,false}
 r:=&DefaultRecordedPathConditions{};v:=&sourceRecordedPathOwner{self:r,w:w,from:from}
 v.branch,k=sourcewriterlist.FlatMapActualOption(from,func(x *PathConditionStackLayer)(sourceoption.Option[Term],bool){return x.sourceLayer.branch,true});if !k{return nil,false}
 v.branchExps,k=sourcewriterlist.FlatMapActualOption(from,func(x *PathConditionStackLayer)(sourceoption.Option[*sourcePathBranchExp],bool){return x.sourceLayer.branchExp,true});if !k{return nil,false}
 v.assumptions,k=sourceRecordedOrderedFlat(from,w.layer.terms,func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[Term],bool){return sourceBuiltinOrderedConcat(x.sourceLayer.global,x.sourceLayer.nonGlobal)});if !k{return nil,false}
 v.assumptionExps,k=sourceRecordedAssumptionExps(from,w.layer);if !k{return nil,false}
 v.defining,k=sourceRecordedOrderedDouble(from,w.layer.terms,func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[Term],bool){return x.sourceLayer.globalDefs,true},func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[Term],bool){return x.sourceLayer.nonGlobalDefs,true});if !k{return nil,false}
 v.definingExps,k=sourceRecordedOrderedDouble(from,w.layer.debug,func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[DebugExp],bool){return x.sourceLayer.globalDefsDebug,true},func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[DebugExp],bool){return x.sourceLayer.nonGlobalDefsDebug,true});if !k{return nil,false}
 v.declarations,k=sourceRecordedOrderedFlat(from,w.layer.decls,func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[Decl],bool){return x.sourceLayer.declarations,true});if !k{return nil,false}
 v.labels,k=sourceRecordedOrderedFlat(from,w.layer.terms,func(x *PathConditionStackLayer)(*sourceBuiltinOrderedSet[Term],bool){return x.sourceLayer.labels,true});if !k{return nil,false}
 nodeIDs,k:=sourcewriterlist.FlatMapActualOption(from,func(x *PathConditionStackLayer)(sourceoption.Option[int32],bool){return x.sourceLayer.infeasibilityNodeID,true});if !k{return nil,false};v.infeasibleNode=sourcewriterlist.HeadOption(nodeIDs)
 for rest:=from;!rest.IsEmpty();rest=rest.DropOne(){if rest.Head().sourceLayer.infeasible{v.infeasible=true;break}}
 // Original two intermediate lazy vals untouched before eager conditionalized.
 v.conditionalized,k=sourceRecordedConditionalized(from,w);if !k{return nil,false}
 r.sourceRecorded=v;return r,sourceRecordedPathKnown(r)
}
