// Scala 2.13.18 generic TreeSeqMap.apply()/from(empty varargs).
package scala21318treeseqmap
import "gobra-direct/viper/deps/scalachamp"
func NewSourceTypedTreeSeqEmptyLiteral[K,V any](keys *scalachamp.Ops[K],module,emptyVarargs func()bool,emptyIterator func()(bool,bool))(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V]
 if module==nil||emptyVarargs==nil||emptyIterator==nil||!module()||!emptyVarargs(){return no,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b *sourceTypedValueBinding[V])(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return no,false}
 b,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
 // Original fresh Builder fields ordering=Zero and ordinal=0.
 zero:=orderingZero;ord:=int32(0)
 more,k:=emptyIterator();if !k||more{return no,false}
 m:=b.Result();if !m.Valid()||m.Len()!=0||m.Factory()!=scalachamp.SmallMapFactory{return no,false}
 o:=&sourceTypedTreeSeqOwner[K,V]{zero:zero,mapping:m,ordinal:ord};o.self=o
 return SourceTypedTreeSeqMap[K,V]{owner:o,ops:ops},true
}
