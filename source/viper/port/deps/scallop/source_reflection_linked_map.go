// Selected JDK21+35 HashMap/LinkedHashMap default insertion-order,
// non-tree-bin primitive for PublicMethods.Key -> MethodList.
// OpenJDK GPLv2 Classpath Exception; publication held.
package scallop
type sourceScallopMethodMapEntry struct{
 hash int32
 key *sourceScallopPublicMethodKey
 value *sourceScallopPublicMethodList
 next,before,after *sourceScallopMethodMapEntry
}
type sourceScallopMethodMap struct{
 self *sourceScallopMethodMap
 table []*sourceScallopMethodMapEntry
 head,tail *sourceScallopMethodMapEntry
 values *sourceScallopMethodMapValues
 threshold,size,modCount int32
 accessOrder bool
 putMode int32
 law sourceScallopMethodKeyLaw
}
func sourceScallopNewMethodMap(law sourceScallopMethodKeyLaw)*sourceScallopMethodMap{
 // Default loadFactor .75, null table and zero threshold,size,modCount;
 // LinkedHashMap default accessOrder false, putMode PUT_NORM.
 m:=&sourceScallopMethodMap{law:law}
 m.self=m
 return m
}
func(m *sourceScallopMethodMap)known()bool{return m!=nil&&m.self==m}
func(m *sourceScallopMethodMap)hash(k *sourceScallopPublicMethodKey)(int32,bool){
 h,known:=sourceScallopMethodKeyHash(k,m.law);if !known{return 0,false}
 return h^int32(uint32(h)>>16),true
}
func(m *sourceScallopMethodMap)matches(e *sourceScallopMethodMapEntry,hash int32,k *sourceScallopPublicMethodKey)(bool,bool){
 if e.hash!=hash{return false,true}
 if e.key==k{return true,true}
 return sourceScallopMethodKeyEqual(k,e.key,m.law)
}
func(m *sourceScallopMethodMap)get(k *sourceScallopPublicMethodKey)(*sourceScallopPublicMethodList,bool){
 if !m.known()||k==nil{return nil,false}
 // Original HashMap.getNode tests table/length before hash demand.
 if len(m.table)==0{return nil,true}
 h,known:=m.hash(k);if !known{return nil,false}
 for e:=m.table[int(uint32(h)&uint32(len(m.table)-1))];e!=nil;e=e.next{
  same,known:=m.matches(e,h,k);if !known{return nil,false}
  if same{if m.accessOrder&&!m.afterNodeAccess(e){return nil,false};return e.value,true}
 }
 return nil,true
}
func(m *sourceScallopMethodMap)resize()bool{
 oldTab:=m.table;oldCap:=len(oldTab);oldThr:=m.threshold
 newCap,newThr:=16,int32(12)
 if oldCap>0{
  // Explicit selected capacity bound, general JDK huge-array/overflow held.
  if oldCap>=1<<20{return false}
  newCap,newThr=oldCap<<1,oldThr<<1
 }else if oldThr>0{return false} // non-default initial capacity held
 m.threshold=newThr
 newTab:=make([]*sourceScallopMethodMapEntry,newCap)
 m.table=newTab
 for j,e:=range oldTab{
  if e==nil{continue}
  oldTab[j]=nil
  if e.next==nil{newTab[int(uint32(e.hash)&uint32(newCap-1))]=e;continue}
  var loHead,loTail,hiHead,hiTail *sourceScallopMethodMapEntry
  for e!=nil{
   next:=e.next
   if uint32(e.hash)&uint32(oldCap)==0{
    if loTail==nil{loHead=e}else{loTail.next=e};loTail=e
   }else{
    if hiTail==nil{hiHead=e}else{hiTail.next=e};hiTail=e
   }
   e=next
  }
  if loTail!=nil{loTail.next=nil;newTab[j]=loHead}
  if hiTail!=nil{hiTail.next=nil;newTab[j+oldCap]=hiHead}
 }
 return true
}
func(m *sourceScallopMethodMap)newNode(hash int32,key *sourceScallopPublicMethodKey,value *sourceScallopPublicMethodList)*sourceScallopMethodMapEntry{
 p:=&sourceScallopMethodMapEntry{hash:hash,key:key,value:value}
 last:=m.tail;m.tail=p
 if last==nil{m.head=p}else{p.before=last;last.after=p}
 return p
}
func(m *sourceScallopMethodMap)afterNodeAccess(e *sourceScallopMethodMapEntry)bool{
 // Original two putMode guards; selected default PUT_NORM and false
 // accessOrder do not inspect/reorder entry links.
 if (m.putMode==2||m.putMode==0&&m.accessOrder)&&m.tail!=e{return false}
 if m.putMode==1&&m.head!=e{return false}
 return true
}
func(m *sourceScallopMethodMap)removeEldestEntry(_ *sourceScallopMethodMapEntry)bool{return false}
func(m *sourceScallopMethodMap)afterNodeInsertion(evict bool)bool{
 if evict{
  first:=m.head
  if first!=nil&&m.removeEldestEntry(first){return false}
 }
 return true
}
func(m *sourceScallopMethodMap)put(key *sourceScallopPublicMethodKey,value *sourceScallopPublicMethodList)(*sourceScallopPublicMethodList,bool){
 if !m.known()||key==nil||value==nil{return nil,false}
 // Original HashMap.put evaluates hash before putVal and table resize.
 h,known:=m.hash(key);if !known{return nil,false}
 if len(m.table)==0&&!m.resize(){return nil,false}
 i:=int(uint32(h)&uint32(len(m.table)-1))
 p:=m.table[i]
 if p==nil{m.table[i]=m.newNode(h,key,value)}else{
  same,known:=m.matches(p,h,key);if !known{return nil,false}
  var e *sourceScallopMethodMapEntry
  if same{e=p}else{
   for binCount:=0;;binCount++{
    e=p.next
    if e==nil{
     p.next=m.newNode(h,key,value)
     if binCount>=7{
      // Original treeifyBin resizes for table length<64; actual tree
      // conversion at larger capacity separately held.
      if len(m.table)>=64||!m.resize(){return nil,false}
     }
     break
    }
    same,known=m.matches(e,h,key);if !known{return nil,false}
    if same{break}
    p=e
   }
  }
  if e!=nil{
   old:=e.value;e.value=value
   if !m.afterNodeAccess(e){return nil,false}
   return old,true
  }
 }
 m.modCount++
 m.size++
 if m.size>m.threshold&&!m.resize(){return nil,false}
 if !m.afterNodeInsertion(true){return nil,false}
 return nil,true
}
