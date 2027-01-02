// Scala 2.13.18 TreeSeqMap.concat insertion-ordered typed Map suffix.
// EPFL and Lightbend Apache License 2.0. Retain actual suffix iterator.
package scala21318treeseqmap
func(m SourceTypedTreeSeqMap[K,V])ConcatMap(suffix SourceTypedTreeSeqMap[K,V],equal func(V,V)(bool,bool))(SourceTypedTreeSeqMap[K,V],bool){
 var no SourceTypedTreeSeqMap[K,V]
 ong,mng,ord,k:=m.fields();if !k||!suffix.Known()||equal==nil{return no,false}
 // Original increment before suffix.iterator and no List projection.
 ord=increment(ord)
 i,k:=suffix.Iterator();if !k{return no,false}
 for{more,k:=i.HasNext();if !k{return no,false};if !more{break}
  pair,k:=i.Next();if !k{return no,false}
  ong,mng,ord,k=sourceTypedConcatOne(ong,mng,ord,pair,equal);if !k{return no,false}
 }
 return sourceTypedConcatResult(m,ong,mng,ord)
}
