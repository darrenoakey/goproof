// Scala 2.13.18 mutable PriorityQueue.scala69–112,
// fixUp/fixDown/unsafeAdd/heapify132–208, enqueue/dequeue/head246–280,
// factory398–412. Apache 2.0.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
type sourceChopperHeapOrder[A any]struct{
 self *sourceChopperHeapOrder[A]
 lt,gteq func(A,A)(bool,bool)
}
func sourceNewChopperHeapOrder[A any](lt,gteq func(A,A)(bool,bool))(*sourceChopperHeapOrder[A],bool){
 if lt==nil||gteq==nil{return nil,false};o:=&sourceChopperHeapOrder[A]{lt:lt,gteq:gteq};o.self=o;return o,true
}
type sourceChopperPriorityQueue[A any]struct{
 self *sourceChopperPriorityQueue[A]
 order *sourceChopperHeapOrder[A]
 resarr *sourceResolverBuffer[A]
}
func sourceNewChopperPriorityQueue[A any](ord *sourceChopperHeapOrder[A])(*sourceChopperPriorityQueue[A],bool){
 if ord==nil||ord.self!=ord||ord.lt==nil||ord.gteq==nil{return nil,false}
 // Original fresh ResizableArrayAccess, initial ArrayBuffer capacity
 // 16 and direct p_size0 += 1 (unused root index0).
 b:=sourceResolverEmptyBuffer[A]();b.size++
 q:=&sourceChopperPriorityQueue[A]{order:ord,resarr:b};q.self=q;return q,true
}
func(q *sourceChopperPriorityQueue[A])known()bool{return q!=nil&&q.self==q&&q.order!=nil&&q.order.self==q.order&&q.resarr.known()&&q.resarr.size>=1}
func(q *sourceChopperPriorityQueue[A])length()int{return q.resarr.size-1}
func(q *sourceChopperPriorityQueue[A])fixUp(m int)bool{
 if !q.known(){return false}
 as:=q.resarr.data;k:=m
 for k>1{
    less,known:=q.order.lt(as[k/2],as[k]);if !known{return false};if !less{break}
    h:=as[k];as[k]=as[k/2];as[k/2]=h;k/=2
 }
 return true
}
func(q *sourceChopperPriorityQueue[A])fixDown(m,n int)(bool,bool){
 if !q.known(){return false,false}
 as:=q.resarr.data;k:=m
 for n>=2*k{
    j:=2*k
    if j<n{
       less,known:=q.order.lt(as[j],as[j+1]);if !known{return false,false};if less{j++}
    }
    greater,known:=q.order.gteq(as[k],as[j]);if !known{return false,false}
    if greater{return k!=m,true}
    h:=as[k];as[k]=as[j];as[j]=h;k=j
 }
 return k!=m,true
}
func(q *sourceChopperPriorityQueue[A])unsafeAdd(elem A)bool{
 if !q.known()||!q.resarr.ensureSize(q.resarr.size+1){return false}
 q.resarr.data[q.resarr.size]=elem
 q.resarr.size++
 return true
}
func(q *sourceChopperPriorityQueue[A])heapifySelected(from int)bool{
 n:=q.length()
 if from<=2{
    for i:=n/2;i>=1;i--{if _,k:=q.fixDown(i,n);!k{return false}}
 }else if n-from<4{
    for i:=from;i<=n;i++{if !q.fixUp(i){return false}}
 }else{return false} // wider batched existing-queue branch held.
 return true
}
func sourceChopperPriorityQueueFrom[A any](v sourcewritervec.SourceWriterEffectVector[A],ord *sourceChopperHeapOrder[A])(*sourceChopperPriorityQueue[A],bool){
 if !v.Known(){return nil,false}
 q,k:=sourceNewChopperPriorityQueue(ord);if !k{return nil,false}
 // Original newBuilder: fresh PQ, all unsafeAdds before result.heapify(1).
 for i:=0;i<v.Len();i++{if !q.unsafeAdd(v.At(i)){return nil,false}}
 if !q.heapifySelected(1){return nil,false};return q,true
}
func(q *sourceChopperPriorityQueue[A])enqueueOne(elem A)bool{
 // Original enqueue(elems*) -> addAll: retained initial size0,
 // singleton actual iterator then heapify(from), not addOne.
 if !q.known(){return false}
 from:=q.resarr.size
 if !q.unsafeAdd(elem){return false}
 return q.heapifySelected(from)
}
func(q *sourceChopperPriorityQueue[A])head()(A,bool){
 var no A
 if !q.known()||q.resarr.size<=1{return no,false}
 return q.resarr.data[1],true
}
func(q *sourceChopperPriorityQueue[A])dequeue()(A,bool){
 var no A
 if !q.known()||q.resarr.size<=1{return no,false}
 q.resarr.size--
 result:=q.resarr.data[1]
 q.resarr.data[1]=q.resarr.data[q.resarr.size]
 q.resarr.data[q.resarr.size]=no
 if _,k:=q.fixDown(1,q.resarr.size-1);!k{return no,false}
 return result,true
}
