// Scala 2.13.18 Queue.scala39–116,120–142,205–215, Apache License 2.0.
// Selected immutable Queue receiver for PrettyPrintPrimitives Dq;
// actual reverse in List and separate out List, private cell identity.
// StrictOptimizedIterableOps273–283 and Iterator.scala1148–1227.
package sourcewriterlist

type sourceQueueCell struct{in,out *cell}
type Queue[A any]struct{owner *sourceQueueCell}
var canonicalQueueEmpty=&sourceQueueCell{}
func EmptyQueue[A any]()Queue[A]{return Queue[A]{canonicalQueueEmpty}}
func(q Queue[A])Known()bool{return q.owner!=nil}
func(q Queue[A])IsEmpty()bool{
    if !q.Known(){panic(Unavailable{})}
    return q.owner.in==nil&&q.owner.out==nil
}
func(q Queue[A])Len()int{
    if !q.Known(){panic(Unavailable{})}
    in:=List[A]{head:q.owner.in,known:true}
    out:=List[A]{head:q.owner.out,known:true}
    // Original independent in.length before out.length.
    return in.Len()+out.Len()
}
func sourceQueueReverse(c *cell)*cell{
    var result *cell
    for ;c!=nil;c=c.tail{result=&cell{head:c.head,tail:result}}
    return result
}
func sourceQueueLast(c *cell)*cell{
    if c==nil{panic(Unavailable{})}
    for c.tail!=nil{c=c.tail}
    return c
}
func sourceQueueElement[A any](c *cell)A{
    if c==nil{panic(Unavailable{})}
    a,ok:=c.head.(A);if !ok{panic(Unavailable{})}
    return a
}
func(q Queue[A])Head()A{
    if !q.Known(){panic(Unavailable{})}
    if q.owner.out!=nil{return sourceQueueElement[A](q.owner.out)}
    if q.owner.in!=nil{return sourceQueueElement[A](sourceQueueLast(q.owner.in))}
    panic(Unavailable{}) // selected original caller guards emptiness
}
func(q Queue[A])Last()A{
    if !q.Known(){panic(Unavailable{})}
    if q.owner.in!=nil{return sourceQueueElement[A](q.owner.in)}
    if q.owner.out!=nil{return sourceQueueElement[A](sourceQueueLast(q.owner.out))}
    panic(Unavailable{})
}
func(q Queue[A])Tail()Queue[A]{
    if !q.Known(){panic(Unavailable{})}
    if q.owner.out!=nil{return Queue[A]{&sourceQueueCell{q.owner.in,q.owner.out.tail}}}
    if q.owner.in!=nil{return Queue[A]{&sourceQueueCell{nil,sourceQueueReverse(q.owner.in).tail}}}
    panic(Unavailable{})
}
func(q Queue[A])Append(x A)Queue[A]{
    if !q.Known(){panic(Unavailable{})}
    // Original enqueue: fresh List cons plus fresh Queue, retain out.
    return Queue[A]{&sourceQueueCell{&cell{head:x,tail:q.owner.in},q.owner.out}}
}
// Actual Queue.iterator uses out.iterator.concat(in.reverse), whose
// second iterator is by-name and forced only after the out iterator.
type sourceQueueIterator[A any]struct{current,reverseInput *cell;pending bool}
func(q Queue[A])iterator()*sourceQueueIterator[A]{
    if !q.Known(){panic(Unavailable{})}
    return &sourceQueueIterator[A]{current:q.owner.out,reverseInput:q.owner.in,pending:true}
}
func(it *sourceQueueIterator[A])hasNext()bool{
    if it.current!=nil{return true}
    if it.pending{it.pending=false;it.current=sourceQueueReverse(it.reverseInput)}
    return it.current!=nil
}
func(it *sourceQueueIterator[A])next()A{
    if !it.hasNext(){panic(Unavailable{})}
    result:=sourceQueueElement[A](it.current);it.current=it.current.tail;return result
}
func(q Queue[A])Init()Queue[A]{
    if q.IsEmpty(){panic(Unavailable{})}
    // IterableOps.init -> strict dropRight(1); actual newBuilder
    // then two independent Queue iterators. Drop is lazy until the
    // first lead.hasNext, after the other iterator is constructed.
    var b listBuilder[A]
    lead:=q.iterator()
    it:=q.iterator()
    if lead.hasNext(){_=lead.next()}
    for lead.hasNext(){b.add(it.next());_=lead.next()}
    // Queue.newBuilder is a ListBuffer.mapResult(new Queue(Nil,x)).
    // Even an empty result is a fresh normal Queue, not EmptyQueue.
    result:=b.finish()
    return Queue[A]{&sourceQueueCell{out:result.head}}
}
