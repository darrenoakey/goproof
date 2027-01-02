// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected LayeredPathConditionStack initial scope, PathConditions.scala.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/scalachamp")
type sourcePathStackWitness struct{
 self *sourcePathStackWitness
 class,stackEmpty,listEmpty,counterClass func()bool
 layer *sourcePathLayerWitness
 mapEmpty func()(any,bool)
 mapProjection func(any,scala21318treeseqmap.SourceTypedTreeSeqMap[int32,int32])bool
 markKeys *scalachamp.Ops[int32]
}
func(w *sourcePathStackWitness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.stackEmpty!=nil&&w.listEmpty!=nil&&w.counterClass!=nil&&w.layer.known()&&w.mapEmpty!=nil&&w.mapProjection!=nil&&w.markKeys!=nil}
type sourcePathStackOwner struct{
 self *LayeredPathConditionStack
 w *sourcePathStackWitness
 layers sourcewriterlist.List[*PathConditionStackLayer]
 markToLength scala21318treeseqmap.SourceTypedTreeSeqMap[int32,int32]
 scopeMarks sourcewriterlist.List[int32]
 markCounter *Counter
 allAssumptions *sourceBuiltinOrderedSet[Term]
 mapIdentity any
}
func sourceNewLayeredPathConditionStack(w *sourcePathStackWitness)(*LayeredPathConditionStack,bool){
 if !w.known()||!w.class(){return nil,false}
 x:=&LayeredPathConditionStack{};o:=&sourcePathStackOwner{self:x,w:w}
 if !w.stackEmpty(){return nil,false};o.layers=sourcewriterlist.Nil[*PathConditionStackLayer]()
 actual,k:=w.mapEmpty();if !k||actual==nil{return nil,false}
 o.markToLength,k=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[int32,int32](w.markKeys);if !k||!w.mapProjection(actual,o.markToLength){return nil,false};o.mapIdentity=actual
 if !w.listEmpty(){return nil,false};o.scopeMarks=sourcewriterlist.Nil[int32]()
 if !w.counterClass(){return nil,false};o.markCounter=sourceNewCounter(0)
 o.allAssumptions,k=sourceBuiltinOrderedEmpty(w.layer.terms);if !k{return nil,false}
 // Original pushScope calls pushLayer before its final :: assignment.
 mark,k:=sourcePathStackInitialPushLayer(o);if !k{return nil,false}
 o.scopeMarks=sourcewriterlist.Cons(mark,o.scopeMarks)
 x.sourceStack=o;return x,sourcePathStackKnown(x)
}
func sourcePathStackInitialPushLayer(o *sourcePathStackOwner)(int32,bool){
 if o==nil||!o.w.known()||!o.layers.Known()||!o.layers.IsEmpty()||!sourceCounterKnown(o.markCounter){return 0,false}
 mark,k:=sourceCounterNext(o.markCounter);if !k{return 0,false}
 // Capture left receiver before RHS original mark->layers.length.
 mapping:=o.markToLength
 pair:=&scala21318treeseqmap.SourceTypedTreeSeqPair[int32,int32]{Key:mark,Value:int32(o.layers.Len())}
 o.markToLength,k=mapping.Updated(pair.Key,pair.Value);if !k{return 0,false}
 // Empty stack short-circuits original config getter.
 if !o.w.stackEmpty(){return 0,false};tmp:=sourcewriterlist.Nil[*sourceBuiltinOrderedSet[DebugExp]]()
 layer,k:=sourceNewPathConditionLayer(o.w.layer);if !k{return 0,false}
 o.layers=sourcewriterlist.Cons(layer,o.layers)
 current:=sourcewriterlist.Head(o.layers);if !sourcePathLayerKnown(current){return 0,false}
 current.sourceLayer.debugStack=tmp
 // Selected tmp.isEmpty means no inheritedDebugExps replacement.
 if !tmp.IsEmpty(){return 0,false}
 return mark,true
}
func sourcePathStackKnown(x *LayeredPathConditionStack)bool{
 if x==nil||x.sourceStack==nil{return false};o:=x.sourceStack
 return o.self==x&&o.w.known()&&o.layers.Known()&&!o.layers.IsEmpty()&&sourcePathLayerKnown(sourcewriterlist.Head(o.layers))&&o.scopeMarks.Known()&&o.markToLength.Known()&&o.mapIdentity!=nil&&sourceCounterKnown(o.markCounter)&&o.allAssumptions.known()
}
func(x *LayeredPathConditionStack)requireOrdinarySourcePathStack(){if x.sourceStack!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"native LayeredPathConditionStack on selected source owner"})}}
