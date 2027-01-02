// Scala 2.13.18 mutable.ListBuffer.scala83–113. EPFL and Lightbend,
// Apache-2.0. Selected original toList then same buffer clear protocol.
package sourcewriterlist

func(b *SourceAppendOnlyListBuffer[A])SnapshotToList()(List[A],bool){
 if !b.known(){return List[A]{},false}
 // Actual aliased = nonEmpty, releaseFence physical held; same cons
 // owner returned, no cloning. No mutation besides clear admitted.
 b.buffer.aliased=b.buffer.length!=0
 return List[A]{head:b.buffer.head,known:true},true
}
func(b *SourceAppendOnlyListBuffer[A])ClearRetained()bool{
 if b==nil||b.self!=b||b.buffer.sealed{return false}
 // Exact original clear order, same ListBuffer object, old aliased
 // cons chain unchanged; subsequent appends use fresh empty store.
 b.buffer.mutation++
 b.buffer.head=nil
 b.buffer.length=0
 b.buffer.last=nil
 b.buffer.aliased=false
 return true
}
