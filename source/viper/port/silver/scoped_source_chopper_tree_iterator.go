// Scala 2.13.18 mutable RedBlackTree.scala98–103/350–365/482–528;
// TreeSet.scala52 and Stack.scala83–86. Apache 2.0.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceChopperTreeKeyIterator[A any]struct{
 owner *sourceChopperTreeSet[A]
 nextNode *sourceChopperRBNode[A]
}
func sourceChopperTreeMin[A any](n *sourceChopperRBNode[A])*sourceChopperRBNode[A]{
 if n==nil{return nil}
 for n.left!=nil{n=n.left};return n
}
func sourceChopperTreeSuccessor[A any](node *sourceChopperRBNode[A])*sourceChopperRBNode[A]{
 if node.right!=nil{return sourceChopperTreeMin(node.right)}
 x,y:=node,node.parent
 for y!=nil&&x==y.right{x=y;y=y.parent}
 return y
}
func(s *sourceChopperTreeSet[A])keysIterator()(*sourceChopperTreeKeyIterator[A],bool){
 if !s.known(){return nil,false}
 // Selected original start=None/end=None. minNode then independent
 // setNullIfAfterEnd is a no-op for actual None end.
 return &sourceChopperTreeKeyIterator[A]{s,sourceChopperTreeMin(s.tree.root)},true
}
func(i *sourceChopperTreeKeyIterator[A])hasNext()bool{return i.nextNode!=nil}
func(i *sourceChopperTreeKeyIterator[A])next()(A,bool){
 var no A
 if i==nil||!i.owner.known()||i.nextNode==nil{return no,false}
 node:=i.nextNode
 i.nextNode=sourceChopperTreeSuccessor(node)
 // Original setNullIfAfterEnd with None, then nextResult key.
 return node.key,true
}
func(s *sourceChopperTreeSet[A])toList()(sourcewriterlist.List[A],bool){
 if !s.known(){return sourcewriterlist.List[A]{},false}
 if s.tree.size==0{return sourcewriterlist.Nil[A](),true}
 it,k:=s.keysIterator();if !k{return sourcewriterlist.List[A]{},false}
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){
    var no A
    if !it.hasNext(){return no,false,true}
    v,k:=it.next();return v,k,k
 })
}
func(s *sourceChopperTreeSet[A])toIndexedSeq()(*sourceResolverBuffer[A],bool){
 if !s.known()||s.tree.size<0{return nil,false}
 // Actual mutable.IndexedSeq delegate ArrayBuffer.from: knownSize,
 // ensureSize(emptyArray, 0, k), actual Iterable.copyToArray and
 // new ArrayBuffer(array,k) without mutation increments.
 size:=int(s.tree.size)
 data:=make([]A,0)
 if size>0{cap:=size;if cap<16{cap=16};data=make([]A,cap)}
 it,k:=s.keysIterator();if !k{return nil,false}
 i:=0
 for i<size&&it.hasNext(){v,k:=it.next();if !k{return nil,false};data[i]=v;i++}
 if i!=size{return nil,false}
 b:=&sourceResolverBuffer[A]{data:data,size:size};b.self=b
 return b,true
}
type sourceChopperArrayBufferView[A any]struct{receiver *sourceResolverBuffer[A]}
type sourceChopperCheckedReverseView[A any]struct{underlying *sourceChopperArrayBufferView[A]}
type sourceChopperCheckedReverseIterator[A any]struct{
 view *sourceChopperCheckedReverseView[A]
 current,remainder int
 expected int32
}
func(i *sourceChopperCheckedReverseIterator[A])hasNext()(bool,bool){
 b:=i.view.underlying.receiver
 if !b.known()||b.mutation!=i.expected{return false,false}
 return i.remainder>0,true
}
func(i *sourceChopperCheckedReverseIterator[A])next()(A,bool){
 var no A
 b:=i.view.underlying.receiver
 if i.remainder<=0{return no,false}
 idx:=b.size-1-i.current
 if idx<0||idx>=b.size{return no,false}
 v:=b.data[idx];i.current++;i.remainder--
 return v,true
}
func(q *sourceParserDeque[A])pushAllTreeSet(s *sourceChopperTreeSet[A])bool{
 if !q.known()||!s.known(){return false}
 // Original Stack.pushAll non-Seq branch mutable.IndexedSeq.from(it)
 // produces actual ArrayBuffer, then view.reverse checked iterator.
 receiver,k:=s.toIndexedSeq();if !k{return false}
 view:=&sourceChopperArrayBufferView[A]{receiver}
 reversed:=&sourceChopperCheckedReverseView[A]{view}
 it:=&sourceChopperCheckedReverseIterator[A]{view:reversed,remainder:receiver.size,expected:receiver.mutation}
 nonempty,k:=it.hasNext();if !k{return false};if !nonempty{return true}
 n:=q.length()
 srcLength:=receiver.size
 finalLength:=srcLength+n
 if finalLength>=1<<30{return false}
 if finalLength>=len(q.array){
    // Original grow path alloc then iterator.copyToArray (checked
    // hasNext then next) before independent original ring copy/reset.
    size:=32;for size<=finalLength{size*=2}
    next:=make([]A,size)
    for i:=0;i<srcLength;i++{more,k:=it.hasNext();if !k||!more{return false};v,k:=it.next();if !k{return false};next[i]=v}
    for i:=0;i<n;i++{next[srcLength+i]=q.at(i)}
    q.array,q.start,q.end=next,0,finalLength
 }else{
    // Original _set(i-srcLength, it.next()) before start is advanced.
    for i:=0;i<srcLength;i++{v,k:=it.next();if !k{return false};q.array[(q.start+i-srcLength)&(len(q.array)-1)]=v}
    q.start=(q.start-srcLength)&(len(q.array)-1)
 }
 return true
}
