// OpenJDK 21+35 Collections.unmodifiableSet and selected
// ArrayList/LinkedHashMap iterators; GPL-2.0-only with Classpath Exception.
// Only actual selected ArrayUnenforcedSet and LinkedKeySet wrappers.
package silver
type sourceGraphIterator[A any]struct{hasNext func()bool;next func()(A,bool)}
type sourceGraphUnmodifiableIterator[A any]struct{i *sourceGraphIterator[A]}
func(w *sourceGraphUnmodifiableIterator[A])hasNext()bool{return w.i.hasNext()}
func(w *sourceGraphUnmodifiableIterator[A])next()(A,bool){return w.i.next()}
type sourceGraphUnmodifiableOwner[A any]struct{size func()(int32,bool);iterator func()*sourceGraphIterator[A]}
func sourceGraphUnmodifiableSet[A any](size func()(int32,bool),iterator func()*sourceGraphIterator[A])*sourceSCCGraphSet[A]{
 // Actual underlying selected class is ArrayUnenforcedSet or
 // LinkedKeySet, neither is Collections.UnmodifiableSet.
 owner:=&sourceGraphUnmodifiableOwner[A]{size,iterator}
 open:=func()*sourceGraphUnmodifiableIterator[A]{
    // Original new anonymous Iterator then backing c.iterator as its
    // final field, retained for independent hasNext and next.
    w:=&sourceGraphUnmodifiableIterator[A]{}
    w.i=owner.iterator()
    if w.i==nil{return nil};return w
 }
 return &sourceSCCGraphSet[A]{size:owner.size,iterator:open,each:func(f func(A)bool)bool{
    w:=open();if w==nil{return false}
    for w.hasNext(){v,k:=w.next();if !k||!f(v){return false}};return true
 }}
}
func(s *sourceGraphUnenforcedSet[A])iterator()*sourceGraphIterator[A]{
 expected:=s.modCount;var cursor int32;lastRet:=int32(-1)
 return &sourceGraphIterator[A]{hasNext:func()bool{return cursor!=s.size},next:func()(A,bool){
   var no A
   if expected!=s.modCount||cursor>=s.size||int(cursor)>=len(s.data){return no,false}
   i:=cursor;cursor=i+1;lastRet=i;return s.data[lastRet],true
 }}
}
func(k *sourceSCCJavaKeys[K,V])linkedIterator()*sourceGraphIterator[K]{
 if k==nil||k.owner==nil||!k.owner.linked{return nil}
 m:=k.owner;next:=m.head;var current *sourceSCCJavaHashNode[K,V];expected:=m.modCount
 return &sourceGraphIterator[K]{hasNext:func()bool{return next!=nil},next:func()(K,bool){
   var no K
   e:=next;if m.modCount!=expected||e==nil{return no,false}
   current=e;next=e.after;return current.key,true
 }}
}
