// Scala 2.13.18 TreeSeqMap.scala109–120,136,460,598–607.
// EPFL and Lightbend Apache License 2.0. Selected typed insertion order.
package scala21318treeseqmap
import "gobra-direct/viper/deps/sourceoption"
func typedExclude[K any](o *sourceTypedOrder[K],ordinal int32)(*sourceTypedOrder[K],bool){
 if o==nil{return nil,true}
 switch o.kind{
 case orderTip:if ordinal==o.ord{return nil,true};return o,true
 case orderBin:
  p,m,l,r:=o.prefix,o.mask,o.left,o.right
  if !orderHasMatch(ordinal,p,m){return o,true}
  var k bool
  if orderZeroBit(ordinal,m){l,k=typedExclude(l,ordinal)}else{r,k=typedExclude(r,ordinal)}
  if !k{return nil,false}
  // Original bin canonical Zero elimination, else fresh Bin.
  if l==nil{return r,true};if r==nil{return l,true};return typedBin(p,m,l,r),true
 }
 return nil,false
}
func(m SourceTypedTreeSeqMap[K,V])Removed(key K)(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V]
 ong,mapping,ordinal,k:=m.fields();if !k{return no,false}
 binding,found,k:=mapping.Get(key);if !k{return no,false}
 opt:=sourceoption.None[*sourceTypedValueBinding[V]]();if found{if binding==nil{return no,false};opt=sourceoption.Some(binding)}
 if opt.IsEmpty(){return m,true}
 // Original new TreeSeqMap arguments ordering.exclude before mapping.removed.
 ong,k=typedExclude(ong,opt.Get().ordinal);if !k{return no,false}
 mapping,k=mapping.RemovedQualified(key);if !k{return no,false}
 return sourceTypedConcatResult(m,ong,mapping,ordinal)
}
func(m SourceTypedTreeSeqMap[K,V])Get(key K)(sourceoption.Option[V],bool){
 var no sourceoption.Option[V]
 _,mapping,_,k:=m.fields();if !k{return no,false}
 binding,found,k:=mapping.Get(key);if !k{return no,false}
 opt:=sourceoption.None[*sourceTypedValueBinding[V]]();if found{if binding==nil{return no,false};opt=sourceoption.Some(binding)}
 // Original independent Option.map(value).
 if opt.IsEmpty(){return sourceoption.None[V](),true};return sourceoption.Some(opt.Get().value),true
}
func(m SourceTypedTreeSeqMap[K,V])Apply(key K)(V,bool){
 var no V;opt,k:=m.Get(key);if !k||opt.IsEmpty(){return no,false};return opt.Get(),true
}
