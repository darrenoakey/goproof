// Scala 2.13.18 TreeSeqMap.scala549–559 actual immutable Ordering.include.
// Copyright EPFL and Lightbend, Inc. Apache License 2.0.
// Retained source String key occurrence, original Patricia tree order.
package scala21318treeseqmap
func(o *ordering)include(ordinal int32,value sourceString)*ordering{
 if o==nil{panic(OrderingUnavailable{"nil source Ordering include"})}
 switch o.kind{
 case orderZero:return tip(ordinal,value)
 case orderTip:
  if ordinal==o.ord{return tip(ordinal,value)}
  return join(ordinal,tip(ordinal,value),o.ord,o)
 case orderBin:
  p,m,l,r:=o.prefix,o.mask,o.left,o.right
  if !orderHasMatch(ordinal,p,m){return join(ordinal,tip(ordinal,value),p,o)}
  if orderZeroBit(ordinal,m){return bin(p,m,l.include(ordinal,value),r)}
  return bin(p,m,l,r.include(ordinal,value))
 default:panic(OrderingUnavailable{"unknown source Ordering"})
 }
}
