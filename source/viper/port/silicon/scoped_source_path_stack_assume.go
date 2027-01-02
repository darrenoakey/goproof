// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// PathConditions.scala206–230/617–625 selected ordinary non-global
// atomic assumption, Noop analysis and original cached conjuncts.
package silicon
import("gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
type sourcePathAssumeWitness struct{
 self *sourcePathAssumeWitness
 stack *sourcePathStackWitness
 conjuncts *sourceTermTopLevelWitness
 pathConditionsModule func()bool
 configOwner *Config
 config func()(*Config,bool)
 dependencyEnabled func(*Config)(bool,bool)
}
func(w *sourcePathAssumeWitness)known(p *LayeredPathConditionStack)bool{return w!=nil&&w.self==w&&sourcePathStackKnown(p)&&w.stack==p.sourceStack.w&&w.conjuncts!=nil&&w.pathConditionsModule!=nil&&w.configOwner!=nil&&w.config!=nil&&w.dependencyEnabled!=nil}
func sourcePathNonGlobalTermKnown(t Term)bool{
 switch x:=t.(type){case *BuiltinEquals:return sourceBuiltinEqualsKnown(x);case *Var:return sourceVarKnown(x)&&x.sourceVar.members.sort==Bool&&sourceAtomicSortKnown(Bool);case *TrueObjT:return sourceBooleanLiteralKnown(x);case *FalseObjT:return sourceBooleanLiteralKnown(x)};return false
}
// Ordinary non-global conjunction: original layer.add receives
// only flattened atoms; top-level PCS add may receive the List And.
func sourcePathAssumptionTermKnown(t Term)bool{
 if sourcePathNonGlobalTermKnown(t){return true}
 x,k:=t.(*And);return k&&sourceAndKnown(x)&&sourcewriterlist.Forall(x.sourceAnd.members.terms,sourcePathAssumptionTermKnown)
}
func sourcePathLayerAddAssumption(l *PathConditionStackLayer,t Term,node sourceoption.Option[int32],w *sourcePathAssumeWitness)bool{
 if !sourcePathLayerKnown(l)||!sourcePathNonGlobalTermKnown(t)||!node.Known()||!node.IsEmpty(){return false}
 // Original assert !And then PathConditions.isGlobal actual module;
 // selected concrete Equals/Boolean neither quantification nor domain.
 if !w.pathConditionsModule(){return false}
 o:=l.sourceLayer
 set,k:=o.nonGlobal.incl(t);if !k{return false};o.nonGlobal=set
 // Original recordsNodeIds independently current config; disabled path.
 cfg,k:=w.config();if !k||cfg!=w.configOwner{return false};enabled,k:=w.dependencyEnabled(cfg);return k&&!enabled
}
func sourcePathStackAddAssumption(p *LayeredPathConditionStack,t Term,node sourceoption.Option[int32],w *sourcePathAssumeWitness)bool{
 if !w.known(p)||!sourcePathAssumptionTermKnown(t)||!node.Known()||!node.IsEmpty(){return false}
 tlcs,k:=sourceTermTopLevel(t,w.conjuncts);if !k{return false}
 // Original retained List.foreach or fitting Vector.foreach;
 // each independent layers.head and atomic add.
 o:=p.sourceStack
 add:=func(atom Term)bool{l:=sourcewriterlist.Head(o.layers);return sourcePathLayerAddAssumption(l,atom,node,w)}
 if tlcs.list.Known(){if !sourcewriterlist.Forall(tlcs.list,add){return false}}else{for i:=0;i<tlcs.vector.Len();i++{if !add(tlcs.vector.At(i)){return false}}}
 // Original layers.head.recordBranchConditionNodeId; selected None
 // short-circuits before branchCondition access.
 l:=sourcewriterlist.Head(o.layers);if !sourcePathLayerKnown(l)||!node.IsEmpty(){return false}
 // Original allAssumptions ++= tlcs uses retained ordered set coll
 // and actual independent List/Vector iterator before per-element incl.
 result:=o.allAssumptions
 var hasNext func()(bool,bool);var next func()(Term,bool)
 if tlcs.list.Known(){it,k:=sourcewriterlist.NewSourceListIterator(tlcs.list);if !k{return false};hasNext,next=it.HasNext,it.Next}else{it,k:=sourcewritervec.NewSourceFittingVectorIterator(tlcs.vector);if !k{return false};hasNext,next=it.HasNext,it.Next}
 for{more,k:=hasNext();if !k{return false};if !more{break};a,k:=next();if !k{return false};result,k=result.incl(a);if !k{return false}}
 o.allAssumptions=result;return sourcePathStackKnown(p)
}
