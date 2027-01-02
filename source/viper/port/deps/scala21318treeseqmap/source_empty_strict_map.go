// Scala 2.13.18 TreeSeqMap.scala224–234,316–350. EPFL and Lightbend
// Apache License 2.0. Selected erased actual empty map.map result.
package scala21318treeseqmap
import "gobra-direct/viper/deps/scalachamp"
func SourceValueTreeSeqEmptyStrictMap(m SourceValueTreeSeqMap)(SourceValueTreeSeqMap,bool){
 var no SourceValueTreeSeqMap
 src,mapping,_,k:=m.fields();if !k||mapping.Len()!=0{return no,false}
 // Original concrete TreeSeqMap.map allocates fresh same-order Builder,
 // then obtains actual ordering.iterator; no callback for Zero.
 b,k:=scalachamp.NewMapBuilder(sourceValueTreeSeqOps,scalachamp.SmallMapFactory);if !k{return no,false}
 ong:=emptyOrdering();ord:=int32(0)
 i:=src.iterator();if i.hasNext(){return no,false}
 out:=b.Result();if !out.Valid()||out.Len()!=0{return no,false}
 o:=&sourceValueTreeSeqOwner{ordering:ong,mapping:out,ordinal:ord};o.self=o
 return SourceValueTreeSeqMap{positive:o},true
}
