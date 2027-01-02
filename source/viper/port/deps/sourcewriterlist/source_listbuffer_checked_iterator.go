// Scala 2.13.18 mutable.ListBuffer.scala56,125–156, Buffer.append
// and MutationTracker.CheckedIterator. EPFL and Lightbend, Apache-2.0.
package sourcewriterlist
func(b *SourceAppendOnlyListBuffer[A])AddOne(v A)bool{return b.known()&&b.buffer.addOne(v)}
func(b *SourceAppendOnlyListBuffer[A])Length()(int32,bool){if !b.known(){return 0,false};return b.buffer.length,true}
type SourceListBufferCheckedIterator[A any]struct{
 self *SourceListBufferCheckedIterator[A]
 owner *SourceAppendOnlyListBuffer[A]
 expected int32
 underlying *SourceListIterator[A]
}
func(b *SourceAppendOnlyListBuffer[A])Iterator()(*SourceListBufferCheckedIterator[A],bool){
 if !b.known(){return nil,false}
 // Original first.iterator before capturing mutationCount by-name.
 inner,k:=NewSourceListIterator(List[A]{head:b.buffer.head,known:true});if !k{return nil,false}
 i:=&SourceListBufferCheckedIterator[A]{owner:b,expected:b.buffer.mutation,underlying:inner};i.self=i
 return i,true
}
func(i *SourceListBufferCheckedIterator[A])HasNext()(bool,bool){
 if i==nil||i.self!=i||i.owner==nil||!i.owner.known()||i.expected!=i.owner.buffer.mutation{return false,false}
 return i.underlying.HasNext()
}
func(i *SourceListBufferCheckedIterator[A])Next()(A,bool){
 var no A;if i==nil||i.self!=i||i.owner==nil||!i.owner.known(){return no,false}
 // Original CheckedIterator.next independently delegates next;
 // mutation count is checked at hasNext only.
 return i.underlying.Next()
}
