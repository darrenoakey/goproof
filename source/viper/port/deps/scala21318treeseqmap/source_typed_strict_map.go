// Scala 2.13.18 TreeSeqMap.scala224–234,316–350,573–596.
// EPFL and Lightbend Apache License 2.0. Selected insertion-order
// unaliased typed Builder and original concrete TreeSeqMap.map.
package scala21318treeseqmap
import "gobra-direct/viper/deps/scalachamp"
func typedAppendInPlace[K any](o,parent *sourceTypedOrder[K],ord int32,key K)(*sourceTypedOrder[K],bool){
 if o==nil{if parent!=nil{return nil,false};return typedTip(ord,key),true}
 switch o.kind{
 case orderTip:
  if o.ord>=ord{return nil,false}
  next:=typedJoin(ord,typedTip(ord,key),o.ord,o)
  if parent==nil{return next,true};parent.right=next;return parent,true
 case orderBin:
  p,m,r:=o.prefix,o.mask,o.right
  if !orderHasMatch(ord,p,m){next:=typedJoin(ord,typedTip(ord,key),p,o);if parent==nil{return next,true};parent.right=next;return parent,true}
  if orderZeroBit(ord,m)||r==nil{return nil,false}
  if _,k:=typedAppendInPlace(r,o,ord,key);!k{return nil,false};return o,true
 }
 return nil,false
}
func SourceTypedTreeSeqStrictMap[K,V,K2,V2 any](m SourceTypedTreeSeqMap[K,V],keys *scalachamp.Ops[K2],equal func(V2,V2)(bool,bool),f func(*SourceTypedTreeSeqPair[K,V])(*SourceTypedTreeSeqPair[K2,V2],bool))(SourceTypedTreeSeqMap[K2,V2],bool){
 var no SourceTypedTreeSeqMap[K2,V2]
 if !m.Known()||equal==nil||f==nil{return no,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b *sourceTypedValueBinding[V2])(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return no,false}
 // Actual builder starts MapBuilderImpl, Zero, ordinal0, alias null.
 b,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
 var ong *sourceTypedOrder[K2];ord:=int32(0)
 // Concrete TreeSeqMap.map uses ordering.iterator and mapping(k)
 // then fresh input tuple; existing iterator lower has same sequence.
 i,k:=m.Iterator();if !k{return no,false}
 for{more,k:=i.HasNext();if !k{return no,false};if !more{break}
  old,k:=i.Next();if !k{return no,false}
  mapped,k:=f(old);if !k||mapped==nil{return no,false}
  // Original destructures callback pair then independent fresh pair
  // passed to builder.addOne.
  pair:=&SourceTypedTreeSeqPair[K2,V2]{Key:mapped.Key,Value:mapped.Value}
  binding,found,k:=b.GetBeforeResult(pair.Key);if !k{return no,false}
  if found{
   if binding==nil{return no,false};same,k:=equal(binding.value,pair.Value);if !k{return no,false}
   if !same&&!b.Add(pair.Key,&sourceTypedValueBinding[V2]{ordinal:binding.ordinal,value:pair.Value}){return no,false}
  }else{
   if !b.Add(pair.Key,&sourceTypedValueBinding[V2]{ordinal:ord,value:pair.Value}){return no,false}
   ong,k=typedAppendInPlace(ong,nil,ord,pair.Key);if !k{return no,false};ord=increment(ord)
  }
 }
 o:=&sourceTypedTreeSeqOwner[K2,V2]{ordering:ong,zero:orderingZero,mapping:b.Result(),ordinal:ord};o.self=o
 return SourceTypedTreeSeqMap[K2,V2]{owner:o,ops:ops},true
}
