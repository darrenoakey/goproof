// Selected Scala mutable.LinkedHashSet source lower; logical backing only.
package silicon

type sourcePreambleLinkedEntry[A any] struct {
 key A
 hash int32
 earlier,later,next *sourcePreambleLinkedEntry[A]
}
type sourcePreambleLinkedSet[A any] struct {
 self *sourcePreambleLinkedSet[A]
 first,last *sourcePreambleLinkedEntry[A]
 table []*sourcePreambleLinkedEntry[A]
 threshold,size int
 hash func(A)(uint32,bool)
 equal func(A,A)(bool,bool)
}
func sourceNewPreambleLinkedSet[A any](hash func(A)(uint32,bool),equal func(A,A)(bool,bool))(*sourcePreambleLinkedSet[A],bool){
 if hash==nil||equal==nil{return nil,false}
 s:=&sourcePreambleLinkedSet[A]{table:make([]*sourcePreambleLinkedEntry[A],16),threshold:12,hash:hash,equal:equal};s.self=s;return s,true
}
func(s *sourcePreambleLinkedSet[A]) known()bool{return s!=nil&&s.self==s&&s.hash!=nil&&s.equal!=nil&&len(s.table)>=16&&s.size>=0&&(s.size==0)==(s.first==nil)&&(s.first==nil)==(s.last==nil)}
func(s *sourcePreambleLinkedSet[A]) grow(newlen int)bool{
 if !s.known()||newlen<=len(s.table)||newlen>1<<20{return false}
 oldlen:=len(s.table);s.threshold=int(float64(newlen)*0.75)
 if s.size==0{s.table=make([]*sourcePreambleLinkedEntry[A],newlen);return true}
 arr:=make([]*sourcePreambleLinkedEntry[A],newlen);copy(arr,s.table);s.table=arr
 preLow:=&sourcePreambleLinkedEntry[A]{};preHigh:=&sourcePreambleLinkedEntry[A]{}
 for oldlen<newlen{
  for i:=0;i<oldlen;i++{
   old:=s.table[i];if old==nil{continue}
   preLow.next=nil;preHigh.next=nil;lastLow,lastHigh:=preLow,preHigh
   for n:=old;n!=nil;{
    next:=n.next
    if n.hash&int32(oldlen)==0{lastLow.next=n;lastLow=n}else{lastHigh.next=n;lastHigh=n}
    n=next
   }
   lastLow.next=nil;if old!=preLow.next{s.table[i]=preLow.next}
   if preHigh.next!=nil{s.table[i+oldlen]=preHigh.next;lastHigh.next=nil}
  }
  oldlen*=2
 }
 return true
}
func(s *sourcePreambleLinkedSet[A]) create(key A,hash int32)*sourcePreambleLinkedEntry[A]{
 e:=&sourcePreambleLinkedEntry[A]{key:key,hash:hash}
 if s.first==nil{s.first=e}else{s.last.later=e;e.earlier=s.last}
 s.last=e;return e
}
func(s *sourcePreambleLinkedSet[A]) add(elem A)(bool,bool){
 if !s.known(){return false,false}
 if s.size+1>=s.threshold&&!s.grow(len(s.table)*2){return false,false}
 orig,k:=s.hash(elem);if !k{return false,false};h:=int32(orig^(orig>>16));idx:=int(h)&(len(s.table)-1);old:=s.table[idx]
 if old==nil{s.table[idx]=s.create(elem,h)}else{
  var prev *sourcePreambleLinkedEntry[A];n:=old
  for n!=nil&&n.hash<=h{
   if n.hash==h{same,k:=s.equal(elem,n.key);if !k{return false,false};if same{return false,true}}
   prev=n;n=n.next
  }
  node:=s.create(elem,h)
  if prev==nil{node.next=old;s.table[idx]=node}else{node.next=prev.next;prev.next=node}
 }
 s.size++;return true,true
}
func(s *sourcePreambleLinkedSet[A]) foreach(f func(A)bool)bool{
 if !s.known()||f==nil{return false};for cur:=s.first;cur!=nil;cur=cur.later{if !f(cur.key){return false}};return true
}
// Actual iterator.next advances to later before strict map invokes f, unlike foreach.
type sourcePreambleLinkedIterator[A any] struct{cur *sourcePreambleLinkedEntry[A]}
func(i *sourcePreambleLinkedIterator[A]) hasNext()bool{return i.cur!=nil}
func(i *sourcePreambleLinkedIterator[A]) next()(A,bool){var zero A;if !i.hasNext(){return zero,false};r:=i.cur.key;i.cur=i.cur.later;return r,true}
type sourcePreambleLinkedBuilder[A any] struct{elems *sourcePreambleLinkedSet[A]}
func sourceMapPreambleLinkedSet[A,B any](s *sourcePreambleLinkedSet[A],f func(A)(B,bool),hash func(B)(uint32,bool),equal func(B,B)(bool,bool))(*sourcePreambleLinkedSet[B],bool){
 if !s.known()||f==nil{return nil,false};elems,k:=sourceNewPreambleLinkedSet(hash,equal);if !k{return nil,false};b:=&sourcePreambleLinkedBuilder[B]{elems:elems}
 it:=&sourcePreambleLinkedIterator[A]{cur:s.first}
 for it.hasNext(){a,k:=it.next();if !k{return nil,false};v,k:=f(a);if !k{return nil,false};if _,k=b.elems.add(v);!k{return nil,false}}
 return b.elems,true
}
