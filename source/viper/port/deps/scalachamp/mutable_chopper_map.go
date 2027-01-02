// Scala 2.13.18 mutable.HashMap.scala53–94,261–292,
// 423–426,484–488,601–618. Apache License 2.0.
package scalachamp
import("math/bits";"gobra-direct/viper/deps/sourceoption")
func NewSourceKnownSizeMutableMap[K,V any](keys *Ops[K],knownSize int)(*SourceMutableLookupMap[K,V],bool){
 if !keys.valid()||knownSize<0||knownSize>1<<20{return nil,false}
 cap:=16
 if knownSize>0{cap=int(float64(knownSize+1)/0.75)}
 n:=cap-1;if n<4{n=4}
 length:=1<<bits.Len(uint(n))
 // Original HashMap.from creates capacity then addAll.sizeHint of
 // same known-size receiver. For selected nonempty length identical;
 // empty default 16 and zero hint cannot grow.
 return &SourceMutableLookupMap[K,V]{table:&groupTable[K,V]{table:make([]*groupNode[K,V],length),threshold:int(float64(length)*0.75),keys:keys}},true
}
func(m *SourceMutableLookupMap[K,V])Len()(int,bool){
 if m==nil||m.table==nil{return 0,false};return m.table.size,true
}
func(m *SourceMutableLookupMap[K,V])Contains(k K)(bool,bool){
 if m==nil||m.table==nil{return false,false}
 t:=m.table
 raw,known:=t.keys.hash(k);if !known{return false,false}
 h:=mutableImprove(raw);node,known:=t.find(k,h,t.bucket(h));return node!=nil,known
}
func(m *SourceMutableLookupMap[K,V])Remove(k K)(sourceoption.Option[V],bool){
 no:=sourceoption.None[V]()
 if m==nil||m.table==nil{return no,false}
 t:=m.table
 raw,k2:=t.keys.hash(k);if !k2{return no,false}
 h:=mutableImprove(raw);idx:=t.bucket(h)
 nd:=t.table[idx]
 if nd==nil{return no,true}
 // Original remove0 tests stored key == elem; unlike lookup.
 if nd.hash==h{
    same,k2:=t.keys.equal(nd.key,k);if !k2{return no,false}
    if same{
       t.table[idx]=nd.next;t.size--
       if nd.vector==nil||len(nd.vector.values)!=1{return no,false}
       return sourceoption.Some(nd.vector.values[0]),true
    }
 }
 prev,next:=nd,nd.next
 for next!=nil&&next.hash<=h{
    if next.hash==h{
       same,k2:=t.keys.equal(next.key,k);if !k2{return no,false}
       if same{
          prev.next=next.next;t.size--
          if next.vector==nil||len(next.vector.values)!=1{return no,false}
          return sourceoption.Some(next.vector.values[0]),true
       }
    }
    prev,next=next,next.next
 }
 return no,true
}
