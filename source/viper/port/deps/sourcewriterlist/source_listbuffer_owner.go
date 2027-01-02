// Scala 2.13.18 mutable ListBuffer.scala77–92,125–156.
// EPFL and Lightbend Apache License 2.0. Selected private append-only
// explicit source owner, exact addAll(List) and first result.
package sourcewriterlist
type SourceAppendOnlyListBuffer[A any]struct{self *SourceAppendOnlyListBuffer[A];buffer sourceAppendOnlyListBuffer[A]}
func NewSourceAppendOnlyListBuffer[A any]()*SourceAppendOnlyListBuffer[A]{b:=&SourceAppendOnlyListBuffer[A]{};b.self=b;return b}
func(b *SourceAppendOnlyListBuffer[A])known()bool{return b!=nil&&b.self==b&&!b.buffer.sealed&&!b.buffer.aliased}
func(b *SourceAppendOnlyListBuffer[A])AddAllList(v List[A])bool{
 if !b.known()||!v.Known(){return false}
 it,k:=NewSourceListIterator(v);if !k{return false};more,k:=it.HasNext();if !k{return false};if !more{return true}
 // Original new ListBuffer.freshFrom(it), it.iterator identity,
 // independent hasNext before first next and complete fresh cons chain.
 fresh:=&sourceAppendOnlyListBuffer[A]{}
 more,k=it.HasNext();if !k{return false}
 if more{
  value,k:=it.Next();if !k{return false};fresh.add(value);fresh.length=1
  for{more,k=it.HasNext();if !k{return false};if !more{break};value,k=it.Next();if !k||fresh.length==2147483647{return false};fresh.add(value);fresh.length++}
 }
 if fresh.length==0||int64(b.buffer.length)+int64(fresh.length)>2147483647{return false}
 // ensureUnaliased increments mutation once, not per element.
 b.buffer.mutation++
 if b.buffer.length==0{b.buffer.head=fresh.head}else{b.buffer.last.tail=fresh.head}
 b.buffer.last=fresh.last;b.buffer.length+=fresh.length
 return true
}
func(b *SourceAppendOnlyListBuffer[A])Result()(List[A],bool){if !b.known(){return List[A]{},false};return b.buffer.result(),true}
