// Scala 2.13.18 TreeSeqMap.updated, insertion order selected.
package scala21318treeseqmap
import "gobra-direct/viper/deps/sourceoption"

func typedInclude[K any](o *sourceTypedOrder[K],ord int32,key K)(*sourceTypedOrder[K],bool){
 if o==nil{return typedTip(ord,key),true}
 switch o.kind{
 case orderTip:
  if ord==o.ord{return typedTip(ord,key),true}
  return typedJoin(ord,typedTip(ord,key),o.ord,o),true
 case orderBin:
  p,m,l,r:=o.prefix,o.mask,o.left,o.right
  if !orderHasMatch(ord,p,m){return typedJoin(ord,typedTip(ord,key),p,o),true}
  if orderZeroBit(ord,m){next,k:=typedInclude(l,ord,key);if !k{return nil,false};return typedBin(p,m,next,r),true}
  next,k:=typedInclude(r,ord,key);if !k{return nil,false};return typedBin(p,m,l,next),true
 }
 return nil,false
}

// Actual mapping.get, selected insertion-order existing/new binding branches.
// Ordinal restart and modification order remain held.
func(m SourceTypedTreeSeqMap[K,V])Updated(key K,value V)(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V]
 ong,mng,ord,k:=m.fields();if !k{return no,false}
 binding,found,k:=mng.Get(key);if !k{return no,false}
 opt:=sourceoption.None[*sourceTypedValueBinding[V]]();if found{if binding==nil{return no,false};opt=sourceoption.Some(binding)}
 if ord==-1&&!opt.IsDefined(){return no,false}
 if opt.IsDefined(){
  o:=opt.Get().ordinal
  ong,k=typedInclude(ong,o,key);if !k{return no,false}
  mng,k=mng.Updated(key,&sourceTypedValueBinding[V]{ordinal:o,value:value});if !k{return no,false}
  return sourceTypedConcatResult(m,ong,mng,ord)
 }
 o1:=increment(ord)
 ong,k=typedAppend(ong,o1,key);if !k{return no,false}
 mng,k=mng.Updated(key,&sourceTypedValueBinding[V]{ordinal:o1,value:value});if !k{return no,false}
 return sourceTypedConcatResult(m,ong,mng,o1)
}
