// OpenJDK 21+35 HashMap.java selected ordinary linked bins,
// GPL-2.0-only with Classpath Exception; pinned original required.
// Actual JGraphT CollectionUtil.newHashMapWithExpectedSize selected
// logical Java Map backing for SCC; tree bins/physical/errors held.
package silver
import "math/bits"
type sourceSCCJavaKeyLaw[K any]struct{hash func(K)(uint32,bool);same,equal func(K,K)(bool,bool)}
type sourceSCCJavaHashNode[K,V any]struct{hash uint32;key K;value V;next *sourceSCCJavaHashNode[K,V];before,after *sourceSCCJavaHashNode[K,V]}
type sourceSCCJavaHashMap[K,V any]struct{
 law *sourceSCCJavaKeyLaw[K];table []*sourceSCCJavaHashNode[K,V]
 size,modCount,threshold int32;loadFactor float32
 values *sourceSCCJavaValues[K,V]
 keys *sourceSCCJavaKeys[K,V]
 linked,accessOrder bool
 head,tail *sourceSCCJavaHashNode[K,V]
}
type sourceSCCJavaValues[K,V any]struct{owner *sourceSCCJavaHashMap[K,V]}
func sourceNewSCCJavaHashMap[K,V any](law *sourceSCCJavaKeyLaw[K],expected *int32)(*sourceSCCJavaHashMap[K,V],bool){
 if law==nil||law.hash==nil||law.same==nil||law.equal==nil{return nil,false}
 m:=&sourceSCCJavaHashMap[K,V]{law:law,loadFactor:0.75}
 if expected!=nil{
   // JGraphT CollectionUtil capacityForSize float arithmetic.
   if *expected<0||*expected>1<<24{return nil,false}
   cap:=int32(float32(*expected)/float32(0.75)+float32(1))
   if cap<=1{m.threshold=1}else{m.threshold=int32(uint32(1)<<bits.Len32(uint32(cap-1)))}
 }
 return m,true
}
func(m *sourceSCCJavaHashMap[K,V])hash(k K)(uint32,bool){
 h,known:=m.law.hash(k);return h^(h>>16),known
}
func(m *sourceSCCJavaHashMap[K,V])matches(n *sourceSCCJavaHashNode[K,V],h uint32,k K)(bool,bool){
 if n.hash!=h{return false,true}
 same,known:=m.law.same(n.key,k);if !known||same{return same,known}
 return m.law.equal(k,n.key)
}
func(m *sourceSCCJavaHashMap[K,V])resize()bool{
 old:=m.table;oldCap:=len(old);oldThr:=m.threshold;newCap:=0;var newThr int32
 if oldCap>0{
   newCap=oldCap<<1;if newCap>1<<26{return false}
   if oldCap>=16{newThr=oldThr<<1}
 }else if oldThr>0{newCap=int(oldThr)}else{newCap=16;newThr=12}
 if newCap<=0||newCap>1<<26{return false}
 if newThr==0{newThr=int32(float32(newCap)*m.loadFactor)}
 m.threshold=newThr
 tab:=make([]*sourceSCCJavaHashNode[K,V],newCap);m.table=tab
 for j:=0;j<oldCap;j++{
   e:=old[j];if e==nil{continue};old[j]=nil
   if e.next==nil{tab[e.hash&uint32(newCap-1)]=e;continue}
   var loHead,loTail,hiHead,hiTail *sourceSCCJavaHashNode[K,V]
   for e!=nil{
      next:=e.next
      if e.hash&uint32(oldCap)==0{if loTail==nil{loHead=e}else{loTail.next=e};loTail=e
      }else{if hiTail==nil{hiHead=e}else{hiTail.next=e};hiTail=e}
      e=next
   }
   if loTail!=nil{loTail.next=nil;tab[j]=loHead}
   if hiTail!=nil{hiTail.next=nil;tab[j+oldCap]=hiHead}
 }
 return true
}
// Selected LinkedHashMap default constructor, after HashMap().
// accessOrder=false, physical Java owner/array held.
func sourceNewSCCJavaLinkedHashMap[K,V any](law *sourceSCCJavaKeyLaw[K])(*sourceSCCJavaHashMap[K,V],bool){
 m,k:=sourceNewSCCJavaHashMap[K,V](law,nil);if !k{return nil,false};m.linked=true;m.accessOrder=false;return m,true
}
func(m *sourceSCCJavaHashMap[K,V])newNode(h uint32,k K,v V)*sourceSCCJavaHashNode[K,V]{
 n:=&sourceSCCJavaHashNode[K,V]{hash:h,key:k,value:v}
 if m.linked{
    last:=m.tail;m.tail=n
    if last==nil{m.head=n}else{n.before=last;last.after=n}
 }
 return n
}
func(m *sourceSCCJavaHashMap[K,V])afterAccess(*sourceSCCJavaHashNode[K,V]){
 if m.linked&&m.accessOrder{panic(SourceAnnotationInfoUnavailable{Stage:"source linked graph Map access order held"})}
}
func(m *sourceSCCJavaHashMap[K,V])removeEldestEntry(*sourceSCCJavaHashNode[K,V])bool{return false}
func(m *sourceSCCJavaHashMap[K,V])afterInsertion(evict bool){
 if m.linked&&evict{first:=m.head;if first!=nil&&m.removeEldestEntry(first){panic(SourceAnnotationInfoUnavailable{Stage:"source linked graph eviction held"})}}
}
func(m *sourceSCCJavaHashMap[K,V])put(k K,v V)(V,bool,bool){
 var no V
 h,known:=m.hash(k);if !known{return no,false,false}
 if len(m.table)==0&&!m.resize(){return no,false,false}
 i:=int(h&uint32(len(m.table)-1));p:=m.table[i]
 if p==nil{m.table[i]=m.newNode(h,k,v)}else{
   equal,known:=m.matches(p,h,k);if !known{return no,false,false}
   var existing *sourceSCCJavaHashNode[K,V]
   if equal{existing=p}else{
      for binCount:=0;;binCount++{
         e:=p.next
         if e==nil{
            p.next=m.newNode(h,k,v)
            if binCount>=7{
               if len(m.table)<64{if !m.resize(){return no,false,false}}else{return no,false,false}
            }
            break
         }
         equal,known:=m.matches(e,h,k);if !known{return no,false,false}
         if equal{existing=e;break};p=e
      }
   }
   if existing!=nil{old:=existing.value;existing.value=v;m.afterAccess(existing);return old,true,true}
 }
 m.modCount++;m.size++
 if m.size>m.threshold&&!m.resize(){return no,false,false}
 m.afterInsertion(true)
 return no,false,true
}
func(m *sourceSCCJavaHashMap[K,V])getNode(k K)(*sourceSCCJavaHashNode[K,V],bool){
 if len(m.table)==0{return nil,true}
 h,known:=m.hash(k);if !known{return nil,false}
 for n:=m.table[h&uint32(len(m.table)-1)];n!=nil;n=n.next{
   equal,known:=m.matches(n,h,k);if !known{return nil,false}
   if equal{return n,true}
 }
 return nil,true
}
func(m *sourceSCCJavaHashMap[K,V])get(k K)(V,bool,bool){
 var no V
 n,k2:=m.getNode(k);if !k2||n==nil{return no,false,k2}
 if m.linked&&m.accessOrder{m.afterAccess(n)}
 return n.value,true,true
}
func(m *sourceSCCJavaHashMap[K,V])containsKey(k K)(bool,bool){n,known:=m.getNode(k);return n!=nil,known}
func(m *sourceSCCJavaHashMap[K,V])valuesView()*sourceSCCJavaValues[K,V]{
 if m.values==nil{m.values=&sourceSCCJavaValues[K,V]{m}};return m.values
}
func(m *sourceSCCJavaHashMap[K,V])eachEntry(f func(K,V)bool)bool{
 if m.linked{
   // Actual LinkedHashIterator constructor and nextNode, insertion order.
   next:=m.head;var current *sourceSCCJavaHashNode[K,V];expected:=m.modCount
   for next!=nil{
      e:=next;if m.modCount!=expected{return false};current=e;next=e.after
      if !f(current.key,current.value){return false}
   }
   return true
 }
 // Original HashIterator ctor first bin scan, nextNode updates next/
 // current and scans next bucket before returning current value.
 expected:=m.modCount;index:=0
 var next,current *sourceSCCJavaHashNode[K,V]
 if len(m.table)!=0&&m.size>0{for index<len(m.table){next=m.table[index];index++;if next!=nil{break}}}
 for next!=nil{
   e:=next;if expected!=m.modCount{return false}
   current=e;next=e.next
   if next==nil{for index<len(m.table){next=m.table[index];index++;if next!=nil{break}}}
   if !f(current.key,current.value){return false}
 }
 return true
}
func(v *sourceSCCJavaValues[K,V])each(f func(V)bool)bool{
 if v==nil||v.owner==nil||f==nil{return false};return v.owner.eachEntry(func(_ K,a V)bool{return f(a)})
}
