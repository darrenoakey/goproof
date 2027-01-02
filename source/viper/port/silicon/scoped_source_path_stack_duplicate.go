// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// PathConditions.scala309–312,767–781 actual duplicate and layer
// Object.clone: retained immutable owners; physical clone unbound.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourcePathDuplicateWitness struct{
 self *sourcePathDuplicateWitness
 stack *sourcePathStackWitness
 counterClass func()bool
 layerClone func(*PathConditionStackLayer)bool
 layerCast func(*PathConditionStackLayer)bool
}
func(w *sourcePathDuplicateWitness)known(x *LayeredPathConditionStack)bool{return w!=nil&&w.self==w&&sourcePathStackKnown(x)&&w.stack==x.sourceStack.w&&w.counterClass!=nil&&w.layerClone!=nil&&w.layerCast!=nil}
func sourcePathStackDuplicate(x *LayeredPathConditionStack,w *sourcePathDuplicateWitness)(*LayeredPathConditionStack,bool){
 if !w.known(x){return nil,false}
 // Original complete fresh LayeredPathConditionStack (including
 // initial pushScope), then immutable fields in exact original order.
 y,k:=sourceNewLayeredPathConditionStack(w.stack);if !k{return nil,false}
 o,p:=x.sourceStack,y.sourceStack
 p.allAssumptions=o.allAssumptions;p.markToLength=o.markToLength;p.mapIdentity=o.mapIdentity;p.scopeMarks=o.scopeMarks
 if !w.counterClass(){return nil,false}
 p.markCounter,k=sourceCounterClone(o.markCounter);if !k{return nil,false}
 // Original complete strict List.map of actual super.clone then
 // asInstanceOf on each layer. The original class contains mutable
 // references to immutable values; new receiver retains their owners.
 layers,k:=sourcewriterlist.MapQualified(o.layers,func(l *PathConditionStackLayer)(*PathConditionStackLayer,bool){
  if !sourcePathLayerKnown(l)||!w.layerClone(l){return nil,false}
  copied:=*l.sourceLayer
  target:=&PathConditionStackLayer{}
  copied.self=target;target.sourceLayer=&copied
  if !sourcePathLayerKnown(target)||!w.layerCast(target){return nil,false}
  return target,true
 });if !k{return nil,false};p.layers=layers
 return y,sourcePathStackKnown(y)
}
