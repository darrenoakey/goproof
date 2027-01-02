// Scala 2.13.18 immutable List.scala576–584 and StrictOptimizedIterableOps.scala32–37.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package sourcewriterlist
// Actual erased Tuple2 of Lists, canonical TupleOfNil across type arguments.
type SourcePartitionPair struct{left,right *cell}
var sourceTupleOfNil=&SourcePartitionPair{}
func PartitionPairLists[A any](p *SourcePartitionPair)(List[A],List[A],bool){
 if p==nil{return List[A]{},List[A]{},false}
 return List[A]{head:p.left,known:true},List[A]{head:p.right,known:true},true
}
func PartitionQualified[A any](v List[A],predicate func(A)(bool,bool))(*SourcePartitionPair,bool){
 if !v.known||predicate==nil{return nil,false}
 if v.IsEmpty(){return sourceTupleOfNil,true}
 var left,right listBuilder[A]
 for c:=v.head;c!=nil;c=c.tail{
  a,ok:=c.head.(A);if !ok{return nil,false}
  yes,known:=predicate(a);if !known{return nil,false}
  if yes{left.add(a)}else{right.add(a)}
 }
 // Original super.partition completes both builder results and the first
 // fresh product before List matches it and replaces the empty-side pair.
 l,r:=left.finish(),right.finish()
 pair:=&SourcePartitionPair{l.head,r.head}
 if pair.left==nil{return &SourcePartitionPair{nil,v.head},true}
 if pair.right==nil{return &SourcePartitionPair{v.head,nil},true}
 return pair,true
}
