// Scala 2.13.18 immutable.LazyList.scala580–595,762–772,
// 1268–1277,1315–1326. Apache License 2.0, EPFL and Lightbend.
// Gobra/Silver ImpureAssumeRewriter.scala67 actual selected finite
// LazyList.from(0).map(placeholder).take(length), no eager forcing.
// Synchronous original local rewrite scope only; general lazy
// monitor, other producers and concurrent evaluation held.
package silver
type sourceDummyFrom struct{index int32;tail *sourceDummyFrom;ready bool}
func(x *sourceDummyFrom)force()bool{
 if x==nil{return false}
 if !x.ready{x.tail=&sourceDummyFrom{index:x.index+1};x.ready=true}
 return true
}
type sourceDummyMapped struct{
 from *sourceDummyFrom
 create func(int32)(Exp,bool)
 head Exp
 tail *sourceDummyMapped
 ready bool
}
func(x *sourceDummyMapped)force()bool{
 if x==nil||x.create==nil{return false}
 if x.ready{return true}
 if !x.from.force(){return false}
 head,known:=x.create(x.from.index);if !known||!sourcePureFunctionNodeOwned(head){return false}
 tail:=&sourceDummyMapped{from:x.from.tail,create:x.create}
 x.head,x.tail,x.ready=head,tail,true
 return true
}
type sourceDummyTaken struct{
 mapped *sourceDummyMapped
 remaining int32
 head Exp
 tail *sourceDummyTaken
 ready bool
 sentinel byte
}
var sourceDummyEmpty=&sourceDummyTaken{ready:true,sentinel:1}
func sourceDummyTake(mapped *sourceDummyMapped,n int32)*sourceDummyTaken{
 if n<=0{return sourceDummyEmpty}
 return &sourceDummyTaken{mapped:mapped,remaining:n}
}
func(x *sourceDummyTaken)force()bool{
 if x==nil{return false}
 if x==sourceDummyEmpty{return true}
 if x.ready{return true}
 if x.remaining<=0||!x.mapped.force(){return false}
 head:=x.mapped.head
 tail:=sourceDummyTake(x.mapped.tail,x.remaining-1)
 x.head,x.tail,x.ready=head,tail,true
 return true
}
func(x *sourceDummyTaken)isEmpty()(bool,bool){
 if !x.force(){return false,false}
 return x==sourceDummyEmpty,true
}
type sourceDummyIterator struct{current *sourceDummyTaken}
func(x *sourceDummyIterator)hasNext()(bool,bool){
 empty,known:=x.current.isEmpty()
 return !empty,known
}
func(x *sourceDummyIterator)next()(Exp,bool){
 empty,known:=x.current.isEmpty();if !known||empty{return nil,false}
 head:=x.current.head
 x.current=x.current.tail
 return head,true
}
func sourceNewDummyMapped(create func(int32)(Exp,bool))*sourceDummyMapped{
 // Original infinite from(0) before actual map returns an unforced node.
 from:=&sourceDummyFrom{index:0}
 return &sourceDummyMapped{from:from,create:create}
}
func sourceDummyLength(x *sourceDummyTaken)(int,bool){
 var size int
 for{
    empty,known:=x.isEmpty();if !known{return 0,false};if empty{return size,true}
    size++
    // Actual LinearSeqOps.length nonEmpty then tail, not iterator.next.
    x=x.tail
 }
}
