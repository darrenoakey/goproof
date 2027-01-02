// Scala 2.13.18 MapFactory.apply -> TreeSeqMap.from non-TreeSeqMap
// actual three reference tuple varargs, selected unique key literals.
package scala21318treeseqmap
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcearrayseq")
func NewSourceTypedTreeSeqTripleLiteral[K,V any](keys *scalachamp.Ops[K],module func()bool,arg func(int)(*SourceTypedTreeSeqPair[K,V],bool),wrap func(*SourceTypedTreeSeqPair[K,V],*SourceTypedTreeSeqPair[K,V],*SourceTypedTreeSeqPair[K,V])bool)(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V]
 if module==nil||arg==nil||wrap==nil||!module(){return no,false}
 // Original Map receiver then all three actual fresh tuple args, and
 // original fresh reference varargs array.
 a,k:=arg(0);if !k||a==nil{return no,false}
 b,k:=arg(1);if !k||b==nil{return no,false}
 c,k:=arg(2);if !k||c==nil{return no,false}
 array,k:=sourcearrayseq.WrapSourceRefTriple(a,b,c,wrap);if !k{return no,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b *sourceTypedValueBinding[V])(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return no,false}
 builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
 var ordering *sourceTypedOrder[K];ord:=int32(0)
 // Original fresh Builder and actual ArraySeq iterator. Duplicate
 // keys, modification ordering and wider builders explicitly held.
 pairs:=[3]*SourceTypedTreeSeqPair[K,V]{a,b,c};i:=0
 if !sourcearrayseq.ForeachSourceIterator(array,func(pair *SourceTypedTreeSeqPair[K,V])bool{
  if i>=3||pair!=pairs[i]{return false};i++
  _,found,k:=builder.GetBeforeResult(pair.Key);if !k||found{return false}
  if !builder.Add(pair.Key,&sourceTypedValueBinding[V]{ordinal:ord,value:pair.Value}){return false}
  ordering,k=typedAppendInPlace(ordering,nil,ord,pair.Key);if !k{return false}
  ord=increment(ord);return true
 })||i!=3{return no,false}
 m:=builder.Result();if !m.Valid()||m.Len()!=3||m.Factory()!=scalachamp.SmallMapFactory{return no,false}
 owner:=&sourceTypedTreeSeqOwner[K,V]{ordering:ordering,zero:orderingZero,mapping:m,ordinal:ord};owner.self=owner
 return SourceTypedTreeSeqMap[K,V]{owner:owner,ops:ops},true
}
