// JGraphT 1.5.0 ArrayUnenforcedSet, Pair and OpenJDK21+35
// ArrayList logical selected operations; EPL-2.0/LGPL-2.1-or-later
// and GPL-2.0-only with Classpath Exception, pinned sources.
// Physical Java arrays/iterator backing, general Set operations held.
package silver
type sourceGraphUnenforcedSet[A any]struct{data []A;size,modCount int32}
func sourceNewGraphUnenforcedSet[A any]()*sourceGraphUnenforcedSet[A]{
 // Actual ArrayUnenforcedSetEdgeSetFactory.createEdgeSet uses capacity1.
 return &sourceGraphUnenforcedSet[A]{data:make([]A,1)}
}
func(s *sourceGraphUnenforcedSet[A])add(a A)bool{
 // ArrayList.add increments modCount first, then add(e,elementData,size).
 s.modCount++;es:=s.data;size:=s.size
 if int(size)==len(es){
    old:=len(es);growth:=old>>1;if growth<1{growth=1}
    next:=old+growth;if next>1<<26{return false}
    n:=make([]A,next);copy(n,es);s.data=n;es=n
 }
 es[size]=a;s.size=size+1;return true
}
func(s *sourceGraphUnenforcedSet[A])each(f func(A)bool)bool{
 expected:=s.modCount;var cursor int32;lastRet:=int32(-1)
 for cursor!=s.size{
   if expected!=s.modCount||cursor>=s.size||int(cursor)>=len(s.data){return false}
   i:=cursor;cursor=i+1;lastRet=i
   if !f(s.data[lastRet]){return false}
 }
 return true
}
func(s *sourceGraphUnenforcedSet[A])first()(A,bool,bool){
 var no A
 if s.size==0{return no,false,true}
 expected:=s.modCount;var cursor int32
 if expected!=s.modCount||cursor>=s.size||int(cursor)>=len(s.data){return no,false,false}
 i:=cursor;cursor=i+1;lastRet:=i
 return s.data[lastRet],true,true
}
func(s *sourceGraphUnenforcedSet[A])unmodifiable()*sourceSCCGraphSet[A]{
 return sourceGraphUnmodifiableSet(func()(int32,bool){return s.size,true},s.iterator)
}
type sourceGraphPair[V any]struct{first,second V}
func sourceGraphPairLaw[V any](law *sourceSCCJavaKeyLaw[V])*sourceSCCJavaKeyLaw[*sourceGraphPair[V]]{
 return &sourceSCCJavaKeyLaw[*sourceGraphPair[V]]{
   same:func(a,b *sourceGraphPair[V])(bool,bool){return a==b,a!=nil&&b!=nil},
   equal:func(a,b *sourceGraphPair[V])(bool,bool){
     if a==nil||b==nil{return false,false};if a==b{return true,true}
     eq:=func(x,y V)(bool,bool){same,k:=law.same(x,y);if !k||same{return same,k};return law.equal(x,y)}
     first,k:=eq(a.first,b.first);if !k||!first{return first,k}
     return eq(a.second,b.second)
   },
   hash:func(a *sourceGraphPair[V])(uint32,bool){
     if a==nil{return 0,false}
     // Actual Objects.hash(first,second) fresh varargs then
     // Arrays.hashCode(Object[]) independent hash callbacks in order.
     vals:=[]V{a.first,a.second};h:=uint32(1)
     for _,v:=range vals{value,k:=law.hash(v);if !k{return 0,false};h=31*h+value}
     return h,true
   },
 }
}
