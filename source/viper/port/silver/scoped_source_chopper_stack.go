// Scala 2.13.18 Stack.scala45/56/91/138, ArrayDeque.scala85–101/304–315.
// Apache 2.0, Scala copyright EPFL and Lightbend. Source-only.
package silver
func(q *sourceParserDeque[A])prepend(v A)bool{
 if !q.known()||!q.ensureSize(q.length()+1){return false}
 q.start=(q.start-1)&(len(q.array)-1)
 q.array[q.start]=v
 return true
}
func(q *sourceParserDeque[A])removeHead()(A,bool){
 var no A
 if !q.known()||q.length()==0{return no,false}
 elem:=q.array[q.start]
 q.array[q.start]=no
 q.start=(q.start+1)&(len(q.array)-1)
 return elem,true
}
