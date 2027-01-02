// Scala 2.13.18 TreeSeqMap.apply()/from(empty varargs).
package scala21318treeseqmap
import "gobra-direct/viper/deps/scalachamp"
// Unlike canonical TreeSeqMap.empty this actual Builder creates a
// distinct TreeSeqMap over its MapBuilderImpl.result small Map0.
// Original module receiver and physical empty varargs/iterator demands
// must be supplied by the selected source caller.
func NewSourceValueTreeSeqEmptyLiteral(module,emptyVarargs func()bool,emptyIterator func()(bool,bool))(SourceValueTreeSeqMap,bool){
 var no SourceValueTreeSeqMap
 if module==nil||emptyVarargs==nil||emptyIterator==nil||!module()||!emptyVarargs(){return no,false}
 b,k:=scalachamp.NewMapBuilder(sourceValueTreeSeqOps,scalachamp.SmallMapFactory);if !k{return no,false}
 ong:=emptyOrdering();ord:=int32(0)
 more,k:=emptyIterator();if !k||more{return no,false}
 mapping:=b.Result();if !mapping.Valid()||mapping.Len()!=0||mapping.Factory()!=scalachamp.SmallMapFactory{return no,false}
 o:=&sourceValueTreeSeqOwner{ordering:ong,mapping:mapping,ordinal:ord};o.self=o
 return SourceValueTreeSeqMap{positive:o},true
}
