// Scala 2.13.18 immutable List.scala250–273.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package sourcewriterlist
// Selected PF.applyOrElse callback distinguishes original private
// sentinel (matched=false) from a matched value and technical refusal.
// Scala physical sentinel, PF and release-fence backing remain held.
func CollectQualified[A,B any](v List[A],applyOrElse func(A)(B,bool,bool))(List[B],bool){
 if !v.known||applyOrElse==nil{return List[B]{},false}
 if v.IsEmpty(){return Nil[B](),true}
 var b listBuilder[B]
 rest:=v.head
 for b.head==nil{
  a,ok:=rest.head.(A);if !ok{return List[B]{},false}
  x,matched,known:=applyOrElse(a);if !known{return List[B]{},false}
  if matched{b.add(x)}
  rest=rest.tail
  if rest==nil{return b.finish(),true}
 }
 for rest!=nil{
  a,ok:=rest.head.(A);if !ok{return List[B]{},false}
  x,matched,known:=applyOrElse(a);if !known{return List[B]{},false}
  if matched{b.add(x)}
  rest=rest.tail
 }
 return b.finish(),true
}
