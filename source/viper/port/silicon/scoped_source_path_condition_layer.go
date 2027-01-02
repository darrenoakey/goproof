// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PathConditions.scala selected PathConditionStackLayer constructor.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourcePathLayerWitness struct{
 self *sourcePathLayerWitness
 class,stackEmpty func()bool
 terms *sourceBuiltinOrderedWitness[Term]
 debug *sourceBuiltinOrderedWitness[DebugExp]
 decls *sourceBuiltinOrderedWitness[Decl]
}
func(w *sourcePathLayerWitness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.stackEmpty!=nil&&w.terms.known()&&w.debug.known()&&w.decls.known()}
type sourcePathBranchExp struct{exp silver.Exp;old sourceoption.Option[silver.Exp]}
type sourcePathAssumptionNode struct{assumption Term;nodeID sourceoption.Option[int32]}
type sourcePathLayerOwner struct{
 self *PathConditionStackLayer;w *sourcePathLayerWitness
 branch sourceoption.Option[Term]
 branchExp sourceoption.Option[*sourcePathBranchExp]
 infeasible bool
 infeasibilityNodeID sourceoption.Option[int32]
 global,nonGlobal *sourceBuiltinOrderedSet[Term]
 globalDebug,nonGlobalDebug *sourceBuiltinOrderedSet[DebugExp]
 globalDefs,nonGlobalDefs *sourceBuiltinOrderedSet[Term]
 globalDefsDebug,nonGlobalDefsDebug *sourceBuiltinOrderedSet[DebugExp]
 declarations *sourceBuiltinOrderedSet[Decl]
 labels *sourceBuiltinOrderedSet[Term]
 branchNodeID sourceoption.Option[int32]
 globalNodes,nonGlobalNodes sourcewritervec.SourceWriterEffectVector[*sourcePathAssumptionNode]
 debugStack sourcewriterlist.List[*sourceBuiltinOrderedSet[DebugExp]]
 inheritedDebug *sourceBuiltinOrderedSet[DebugExp]
}
func sourceNewPathConditionLayer(w *sourcePathLayerWitness)(*PathConditionStackLayer,bool){
 if !w.known()||!w.class(){return nil,false}
 x:=&PathConditionStackLayer{};o:=&sourcePathLayerOwner{self:x,w:w}
 o.branch=sourceoption.None[Term]();o.branchExp=sourceoption.None[*sourcePathBranchExp]();o.infeasible=false;o.infeasibilityNodeID=sourceoption.None[int32]()
 var k bool
 o.global,k=sourceBuiltinOrderedEmpty(w.terms);if !k{return nil,false}
 o.nonGlobal,k=sourceBuiltinOrderedEmpty(w.terms);if !k{return nil,false}
 o.globalDebug,k=sourceBuiltinOrderedEmpty(w.debug);if !k{return nil,false}
 o.nonGlobalDebug,k=sourceBuiltinOrderedEmpty(w.debug);if !k{return nil,false}
 o.globalDefs,k=sourceBuiltinOrderedEmpty(w.terms);if !k{return nil,false}
 o.nonGlobalDefs,k=sourceBuiltinOrderedEmpty(w.terms);if !k{return nil,false}
 o.globalDefsDebug,k=sourceBuiltinOrderedEmpty(w.debug);if !k{return nil,false}
 o.nonGlobalDefsDebug,k=sourceBuiltinOrderedEmpty(w.debug);if !k{return nil,false}
 o.declarations,k=sourceBuiltinOrderedEmpty(w.decls);if !k{return nil,false}
 o.labels,k=sourceBuiltinOrderedEmpty(w.terms);if !k{return nil,false}
 o.branchNodeID=sourceoption.None[int32]()
 o.globalNodes=sourcewritervec.EmptySourceVector[*sourcePathAssumptionNode]()
 o.nonGlobalNodes=sourcewritervec.EmptySourceVector[*sourcePathAssumptionNode]()
 if !w.stackEmpty(){return nil,false};o.debugStack=sourcewriterlist.Nil[*sourceBuiltinOrderedSet[DebugExp]]()
 o.inheritedDebug,k=sourceBuiltinOrderedEmpty(w.debug);if !k{return nil,false}
 x.sourceLayer=o
 return x,sourcePathLayerKnown(x)
}
func sourcePathLayerKnown(x *PathConditionStackLayer)bool{
 if x==nil||x.sourceLayer==nil{return false};o:=x.sourceLayer
 return o.self==x&&o.w.known()&&o.branch.Known()&&o.branchExp.Known()&&o.infeasibilityNodeID.Known()&&o.branchNodeID.Known()&&o.global.known()&&o.nonGlobal.known()&&o.globalDebug.known()&&o.nonGlobalDebug.known()&&o.globalDefs.known()&&o.nonGlobalDefs.known()&&o.globalDefsDebug.known()&&o.nonGlobalDefsDebug.known()&&o.declarations.known()&&o.labels.known()&&o.globalNodes.Known()&&o.nonGlobalNodes.Known()&&o.debugStack.Known()&&o.inheritedDebug.known()
}
func(x *PathConditionStackLayer)requireOrdinarySourcePathLayer(){if x.sourceLayer!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"native PathConditionStackLayer on selected source owner"})}}
