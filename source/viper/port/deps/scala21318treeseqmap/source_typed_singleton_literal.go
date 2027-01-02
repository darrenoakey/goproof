// Scala 2.13.18 TreeSeqMap MapFactory.apply selected singleton actual
// reference ArraySeq, ordinary from -> fresh Builder/MapBuilderImpl.
package scala21318treeseqmap
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcearrayseq")
func NewSourceTypedTreeSeqSingletonLiteral[K,V any](keys *scalachamp.Ops[K],module func()bool,arg func()(*SourceTypedTreeSeqPair[K,V],bool),wrap func(*SourceTypedTreeSeqPair[K,V])bool)(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V]
 if module==nil||arg==nil||wrap==nil||!module(){return no,false}
 pair,k:=arg();if !k||pair==nil{return no,false}
 array,k:=sourcearrayseq.WrapSourceRefOne(pair,wrap);if !k{return no,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b *sourceTypedValueBinding[V])(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return no,false}
 b,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
 var ong *sourceTypedOrder[K];ord:=int32(0)
 // Original fresh TreeSeqMap.Builder before actual source ArraySeq
 // iterator. Initial key getOrElse missed before actual binding add
 // and appendInPlace then increment. Wider duplicate paths held.
 if !sourcearrayseq.ForeachSourceIterator(array,func(p *SourceTypedTreeSeqPair[K,V])bool{
  if p!=pair{return false}
  _,found,k:=b.GetBeforeResult(p.Key);if !k||found{return false}
  if !b.Add(p.Key,&sourceTypedValueBinding[V]{ordinal:ord,value:p.Value}){return false}
  ong,k=typedAppendInPlace(ong,nil,ord,p.Key);if !k{return false}
  ord=increment(ord);return true
 }){return no,false}
 m:=b.Result();if !m.Valid()||m.Len()!=1||m.Factory()!=scalachamp.SmallMapFactory{return no,false}
 o:=&sourceTypedTreeSeqOwner[K,V]{ordering:ong,zero:orderingZero,mapping:m,ordinal:ord};o.self=o
 return SourceTypedTreeSeqMap[K,V]{owner:o,ops:ops},true
}
