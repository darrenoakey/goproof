// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PathConditions.scala644–670,753: actual selected nonempty
// pushLayer, pushScope and mark; debugging false path.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourcePathStackMarkWitness struct{
 self *sourcePathStackMarkWitness
 stack *LayeredPathConditionStack
 verifierConfig func()(*Config,bool)
 debug func(*Config)(bool,bool)
}
func(w *sourcePathStackMarkWitness)known(x *LayeredPathConditionStack)bool{return w!=nil&&w.self==w&&w.stack==x&&sourcePathStackKnown(x)&&w.verifierConfig!=nil&&w.debug!=nil}
func sourcePathStackPushLayer(x *LayeredPathConditionStack,w *sourcePathStackMarkWitness)(int32,bool){
 if !w.known(x){return 0,false};o:=x.sourceStack
 mark,k:=sourceCounterNext(o.markCounter);if !k{return 0,false}
 // Original captured current map receiver before fresh pair argument.
 mapping:=o.markToLength;n:=o.layers.Len();if int(int32(n))!=n{return 0,false}
 pair:=&scala21318treeseqmap.SourceTypedTreeSeqPair[int32,int32]{Key:mark,Value:int32(n)}
 o.markToLength,k=mapping.Updated(pair.Key,pair.Value);if !k{return 0,false}
 // Original nonempty layers first, then independent Config/debug.
 if o.layers.IsEmpty(){return 0,false}
 c,k:=w.verifierConfig();if !k||c==nil{return 0,false}
 debug,k:=w.debug(c);if !k||debug{return 0,false}
 if !o.w.stackEmpty(){return 0,false};tmp:=sourcewriterlist.Nil[*sourceBuiltinOrderedSet[DebugExp]]()
 // Original new layer before old receiver of right-associative +:.
 layer,k:=sourceNewPathConditionLayer(o.w.layer);if !k{return 0,false}
 o.layers=sourcewriterlist.Cons(layer,o.layers)
 current:=sourcewriterlist.Head(o.layers);if !sourcePathLayerKnown(current){return 0,false}
 current.sourceLayer.debugStack=tmp
 if !tmp.IsEmpty(){return 0,false}
 return mark,sourcePathStackKnown(x)
}
func sourcePathStackMark(x *LayeredPathConditionStack,w *sourcePathStackMarkWitness)(int32,bool){return sourcePathStackPushLayer(x,w)}
func sourcePathStackPushScope(x *LayeredPathConditionStack,w *sourcePathStackMarkWitness)bool{
 mark,k:=sourcePathStackPushLayer(x,w);if !k{return false}
 x.sourceStack.scopeMarks=sourcewriterlist.Cons(mark,x.sourceStack.scopeMarks);return sourcePathStackKnown(x)
}
