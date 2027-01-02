// OpenJDK 21+35 ArrayDeque.java/LinkedList.java/Vector.java,
// GPL-2.0-only with Classpath Exception, see pinned originals.
// Selected logical collection operations for Kosaraju source DFS;
// physical Java allocation/synchronization/release fences and large
// array/error paths held, no publication clearance.
package silver
type sourceSCCJDKDeque[A any] struct{elements []*A;head,tail int}
func sourceNewSCCJDKDeque[A any]()*sourceSCCJDKDeque[A]{return &sourceSCCJDKDeque[A]{elements:make([]*A,17)}}
func sourceSCCJDKInc(i,m int)int{i++;if i==m{return 0};return i}
func sourceSCCJDKDec(i,m int)int{i--;if i<0{return m-1};return i}
func(q *sourceSCCJDKDeque[A])empty()bool{return q.head==q.tail}
func(q *sourceSCCJDKDeque[A])grow()bool{
 old:=len(q.elements);jump:=old>>1;if old<64{jump=old+2}
 next:=old+jump
 if next>1<<26{return false} // selected safe normal array-size branch
 es:=make([]*A,next);copy(es,q.elements);q.elements=es
 if q.tail<q.head||(q.tail==q.head&&es[q.head]!=nil){
   space:=next-old
   copy(es[q.head+space:q.head+space+old-q.head],es[q.head:old])
   start:=q.head;q.head+=space
   for i:=start;i<q.head;i++{es[i]=nil}
 }
 return true
}
func(q *sourceSCCJDKDeque[A])add(v *A)bool{
 if v==nil{return false}
 es:=q.elements
 es[q.tail]=v
 q.tail=sourceSCCJDKInc(q.tail,len(es))
 if q.head==q.tail{return q.grow()}
 return true
}
func(q *sourceSCCJDKDeque[A])removeLast()(*A,bool){
 es:=q.elements;t:=sourceSCCJDKDec(q.tail,len(es));v:=es[t]
 if v==nil{return nil,false}
 q.tail=t;es[t]=nil;return v,true
}
type sourceSCCJDKListNode[A any]struct{prev *sourceSCCJDKListNode[A];item A;next *sourceSCCJDKListNode[A]}
type sourceSCCJDKList[A any]struct{first,last *sourceSCCJDKListNode[A];size,modCount int32}
func(l *sourceSCCJDKList[A])addFirst(v A){
 f:=l.first;n:=&sourceSCCJDKListNode[A]{item:v,next:f};l.first=n
 if f==nil{l.last=n}else{f.prev=n}
 l.size++;l.modCount++
}
func(l *sourceSCCJDKList[A])each(f func(A)bool)bool{
 // Original ListItr(0), expectedModCount and nextIndex.
 expected:=l.modCount;var next *sourceSCCJDKListNode[A]
 if l.size!=0{next=l.first};var index int32
 var lastReturned *sourceSCCJDKListNode[A]
 for index<l.size{
   if expected!=l.modCount||next==nil{return false}
   lastReturned=next;next=next.next;index++
   if !f(lastReturned.item){return false}
 }
 return true
}
type sourceSCCJDKVector[A any]struct{elements []A;count,capacityIncrement,modCount int32}
func sourceNewSCCJDKVector[A any]()*sourceSCCJDKVector[A]{return &sourceSCCJDKVector[A]{elements:make([]A,10)}}
func(v *sourceSCCJDKVector[A])add(a A)bool{
 // Original synchronized add increments modCount before helper.
 v.modCount++;s:=int(v.count);es:=v.elements
 if s==len(es){
   old:=len(es);pref:=old;if v.capacityIncrement>0{pref=int(v.capacityIncrement)}
   if pref<1{pref=1};length:=old+pref
   if length>1<<26{return false}
   es=make([]A,length);copy(es,v.elements);v.elements=es
 }
 es[s]=a;v.count=int32(s+1);return true
}
func(v *sourceSCCJDKVector[A])each(f func(A)bool)bool{
 // Original Vector.Itr cursor, lastRet and expectedModCount.
 var cursor int32;lastRet:=int32(-1);expected:=v.modCount
 for cursor!=v.count{
   if expected!=v.modCount||cursor>=v.count{return false}
   i:=cursor;cursor=i+1;lastRet=i
   if !f(v.elements[lastRet]){return false}
 }
 return true
}
