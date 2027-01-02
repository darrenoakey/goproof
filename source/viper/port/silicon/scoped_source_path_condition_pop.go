// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PathConditions.scala649–654,675–696 selected scope pop with
// empty removed assumption sets. Actual map removal and List.dropWhile.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
func sourcePathStackPopScope(x *LayeredPathConditionStack)bool{
 if !sourcePathStackKnown(x){return false};o:=x.sourceStack
 // Initial constructor scope remains; original outer procedure only
 // pops a selected nested scope. Actual head before tail assignment.
 if o.scopeMarks.Len()<2{return false}
 mark:=sourcewriterlist.Head(o.scopeMarks);o.scopeMarks=sourcewriterlist.DropOne(o.scopeMarks)
 return sourcePathStackPopLayersEmpty(x,mark)
}
// Original popUntilMark asserts contained mark, does not touch
// scopeMarks, and delegates same selected popLayersAndRemoveMark.
func sourcePathStackPopUntilMarkEmpty(x *LayeredPathConditionStack,mark int32,predef func()bool)bool{
 if !sourcePathStackKnown(x)||predef==nil||!predef(){return false}
 // Original Predef.assert receiver before markToLength.contains;
 // true guard leaves deferred message unforced.
 present,k:=x.sourceStack.markToLength.Contains(mark);if !k||!present{return false}
 return sourcePathStackPopLayersEmpty(x,mark)
}
func sourcePathStackPopLayersEmpty(x *LayeredPathConditionStack,mark int32)bool{
 if !sourcePathStackKnown(x){return false};o:=x.sourceStack
 target,k:=o.markToLength.Apply(mark);if !k{return false}
 n:=o.layers.Len();if int(int32(n))!=n{return false}
 drop:=int32(n)-target;if drop<=0||target<=0{return false}
 o.markToLength,k=o.markToLength.Removed(mark);if !k{return false}
 // Original dropWhile predicate removes assumptions even on the
 // final false result, then independent tail drops that layer too.
 remaining:=o.layers;var i int32
 for !remaining.IsEmpty(){
  layer:=sourcewriterlist.Head(remaining);if !sourcePathLayerKnown(layer){return false}
  i++
  left:=o.allAssumptions
  // Actual layer.assumptions = global ++ nonGlobal; independent
  // original concat iterator then removedAll suffix.iterator.foldLeft.
  removed,k:=sourceBuiltinOrderedConcat(layer.sourceLayer.global,layer.sourceLayer.nonGlobal);if !k{return false}
  it,k:=removed.iterator();if !k{return false};more,k:=it.hasNext();if !k||more{return false} // positive removal held
  o.allAssumptions=left
  if i>=drop{break}
  remaining=sourcewriterlist.DropOne(remaining)
 }
 if remaining.IsEmpty()||i!=drop{return false}
 o.layers=sourcewriterlist.DropOne(remaining)
 return sourcePathStackKnown(x)
}
