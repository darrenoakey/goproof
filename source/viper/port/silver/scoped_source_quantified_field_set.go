// Selected Scala mutable.LinkedHashSet source lower; logical backing only.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"

type sourceQuantifiedLinkedEntry[A any] struct {
 key A
 hash int32
 earlier,later,next *sourceQuantifiedLinkedEntry[A]
}
type sourceQuantifiedLinkedSet[A any] struct {
 self *sourceQuantifiedLinkedSet[A]
 first,last *sourceQuantifiedLinkedEntry[A]
 table []*sourceQuantifiedLinkedEntry[A]
 threshold,size int
 hash func(A)(uint32,bool)
 equal func(A,A)(bool,bool)
}
func sourceNewQuantifiedLinkedSet[A any](hash func(A)(uint32,bool),equal func(A,A)(bool,bool))(*sourceQuantifiedLinkedSet[A],bool){
 if hash==nil||equal==nil{return nil,false}
 s:=&sourceQuantifiedLinkedSet[A]{table:make([]*sourceQuantifiedLinkedEntry[A],16),threshold:12,hash:hash,equal:equal};s.self=s;return s,true
}
func(s *sourceQuantifiedLinkedSet[A]) known()bool{return s!=nil&&s.self==s&&s.hash!=nil&&s.equal!=nil&&len(s.table)>=16&&s.size>=0&&(s.size==0)==(s.first==nil)&&(s.first==nil)==(s.last==nil)}
func(s *sourceQuantifiedLinkedSet[A]) grow(newlen int)bool{
 if !s.known()||newlen<=len(s.table)||newlen>1<<20{return false}
 oldlen:=len(s.table);s.threshold=int(float64(newlen)*0.75)
 if s.size==0{s.table=make([]*sourceQuantifiedLinkedEntry[A],newlen);return true}
 arr:=make([]*sourceQuantifiedLinkedEntry[A],newlen);copy(arr,s.table);s.table=arr
 preLow:=&sourceQuantifiedLinkedEntry[A]{};preHigh:=&sourceQuantifiedLinkedEntry[A]{}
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
func(s *sourceQuantifiedLinkedSet[A]) create(key A,hash int32)*sourceQuantifiedLinkedEntry[A]{
 e:=&sourceQuantifiedLinkedEntry[A]{key:key,hash:hash}
 if s.first==nil{s.first=e}else{s.last.later=e;e.earlier=s.last}
 s.last=e;return e
}
func(s *sourceQuantifiedLinkedSet[A]) add(elem A)(bool,bool){
 if !s.known(){return false,false}
 if s.size+1>=s.threshold&&!s.grow(len(s.table)*2){return false,false}
 orig,k:=s.hash(elem);if !k{return false,false};h:=int32(orig^(orig>>16));idx:=int(h)&(len(s.table)-1);old:=s.table[idx]
 if old==nil{s.table[idx]=s.create(elem,h)}else{
  var prev *sourceQuantifiedLinkedEntry[A];n:=old
  for n!=nil&&n.hash<=h{
   if n.hash==h{same,k:=s.equal(elem,n.key);if !k{return false,false};if same{return false,true}}
   prev=n;n=n.next
  }
  node:=s.create(elem,h)
  if prev==nil{node.next=old;s.table[idx]=node}else{node.next=prev.next;prev.next=node}
 }
 s.size++;return true,true
}
func(s *sourceQuantifiedLinkedSet[A]) foreach(f func(A)bool)bool{
 if !s.known()||f==nil{return false};for cur:=s.first;cur!=nil;cur=cur.later{if !f(cur.key){return false}};return true
}
// Actual iterator.next advances to later before strict map invokes f, unlike foreach.
type sourceQuantifiedLinkedIterator[A any] struct{cur *sourceQuantifiedLinkedEntry[A]}
func(i *sourceQuantifiedLinkedIterator[A]) hasNext()bool{return i.cur!=nil}
func(i *sourceQuantifiedLinkedIterator[A]) next()(A,bool){var zero A;if !i.hasNext(){return zero,false};r:=i.cur.key;i.cur=i.cur.later;return r,true}

// Original mutable.LinkedHashSet[Field]() constructor path. Field
// structural owner law is the reviewed actual case primary type.
type ScopedSourceQuantifiedFieldSet struct{self *ScopedSourceQuantifiedFieldSet;set *sourceQuantifiedLinkedSet[*Field]}
func sourceNewQuantifiedFieldSet()(*ScopedSourceQuantifiedFieldSet,bool){
    set,k:=sourceNewQuantifiedLinkedSet(sourceTriggerFieldKeyHash,sourceTriggerFieldKeyEqual);if !k{return nil,false}
    s:=&ScopedSourceQuantifiedFieldSet{set:set};s.self=s
    // Actual from(Nil): sizeHint(knownSize0,delta0) does not
    // grow; inherited Growable.addAll sees canonical empty iterator.
    it,k:=sourcewriterlist.NewSourceListIterator(sourcewriterlist.Nil[*Field]());if !k{return nil,false};more,k:=it.HasNext()
    return s,k&&!more
}
func(s *ScopedSourceQuantifiedFieldSet)known()bool{return s!=nil&&s.self==s&&s.set.known()}
func(s *ScopedSourceQuantifiedFieldSet)addOne(f *Field)bool{
    if !s.known()||!sourcePureFunctionNodeOwned(f){return false}
    _,k:=s.set.add(f);return k
}
type ScopedSourceQuantifiedFieldIterator struct{self *ScopedSourceQuantifiedFieldIterator;owner *ScopedSourceQuantifiedFieldSet;lower *sourceQuantifiedLinkedIterator[*Field]}
func ScopedSourceQuantifiedFieldsIterator(s *ScopedSourceQuantifiedFieldSet)(*ScopedSourceQuantifiedFieldIterator,bool){
    if !s.known(){return nil,false};x:=&ScopedSourceQuantifiedFieldIterator{owner:s,lower:&sourceQuantifiedLinkedIterator[*Field]{cur:s.set.first}};x.self=x;return x,true
}
func(i *ScopedSourceQuantifiedFieldIterator)HasNext()(bool,bool){
    if i==nil||i.self!=i||!i.owner.known()||i.lower==nil{return false,false};return i.lower.hasNext(),true
}
func(i *ScopedSourceQuantifiedFieldIterator)Next()(*Field,bool){
    if i==nil||i.self!=i||!i.owner.known()||i.lower==nil{return nil,false};v,k:=i.lower.next();return v,k&&sourcePureFunctionNodeOwned(v)
}
func ScopedSourceQuantifiedFieldSetKnown(s *ScopedSourceQuantifiedFieldSet)bool{return s.known()}

// Original retained Field first-list case key law. Same is technical
// actual reference correspondence, never inferred from structural value.
func ScopedSourceSiliconQuantifiedFieldHash(f *Field)(uint32,bool){return sourceTriggerFieldKeyHash(f)}
func ScopedSourceSiliconQuantifiedFieldEqual(a,b *Field)(bool,bool){return sourceTriggerFieldKeyEqual(a,b)}
func ScopedSourceSiliconQuantifiedFieldKnown(f *Field)bool{return sourcePureFunctionNodeOwned(f)&&f!=nil}
