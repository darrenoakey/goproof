// Source: Scala 2.13.18 mutable.HashMap.scala:55–92,230–256,
// 428–436,491,635–638. Reuse reviewed mutable grouping table substrate.
package scalachamp

import "gobra-direct/viper/deps/sourceoption"

// SourceMutableLookupMap supports the non-iterating get/addOne/clear
// source domain, retaining actual table capacity after clear. Values
// are single retained records, not Vector builder semantics.
type SourceMutableLookupMap[K,V any] struct{table *groupTable[K,V]}
func NewSourceMutableLookupMap[K,V any](keys *Ops[K])(*SourceMutableLookupMap[K,V],bool){
    if !keys.valid(){return nil,false}
    return &SourceMutableLookupMap[K,V]{table:&groupTable[K,V]{table:make([]*groupNode[K,V],16),threshold:12,keys:keys}},true
}
func (m *SourceMutableLookupMap[K,V])Get(k K)(v V,found,known bool){
    if m==nil||m.table==nil{return v,false,false}
    t:=m.table
    raw,ok:=t.keys.hash(k);if !ok{return v,false,false}
    h:=mutableImprove(raw)
    n,ok:=t.find(k,h,t.bucket(h));if !ok{return v,false,false}
    if n==nil{return v,false,true}
    if n.vector==nil||len(n.vector.values)!=1{return v,false,false}
    return n.vector.values[0],true,true
}
func (m *SourceMutableLookupMap[K,V])AddOne(k K,v V)bool{
    if m==nil||m.table==nil{return false}
    t:=m.table
    // Actual HashMap.addOne -> put0 grows BEFORE computing this key's
    // hash, even for an existing key; repeat collision comparison.
    if t.size+1>=t.threshold{t.grow()}
    raw,ok:=t.keys.hash(k);if !ok{return false}
    h:=mutableImprove(raw)
    return t.put(k,h,t.bucket(h),&groupVector[V]{values:[]V{v}})
}
func (m *SourceMutableLookupMap[K,V])Clear(){
    clear(m.table.table)
    m.table.size=0
}

// Actual Scala mutable.HashMap.put(key,value) getOld=true. One
// growth/hash/bucket traversal, retain previous actual value and
// create fresh Some only after replacing node value; insert None.
func(m *SourceMutableLookupMap[K,V])Put(k K,v V)(sourceoption.Option[V],bool){
    none:=sourceoption.None[V]()
    if m==nil||m.table==nil{return none,false}
    t:=m.table
    if t.size+1>=t.threshold{t.grow()}
    raw,known:=t.keys.hash(k);if !known{return none,false}
    h:=mutableImprove(raw)
    idx:=t.bucket(h)
    var prev *groupNode[K,V]
    n:=t.table[idx]
    for n!=nil&&n.hash<=h{
        if n.hash==h{
            equal,known:=t.keys.equal(k,n.key);if !known{return none,false}
            if equal{
                if n.vector==nil||len(n.vector.values)!=1{return none,false}
                old:=n.vector.values[0]
                n.vector=&groupVector[V]{values:[]V{v}}
                return sourceoption.Some(old),true
            }
        }
        prev,n=n,n.next
    }
    entry:=&groupNode[K,V]{key:k,hash:h,vector:&groupVector[V]{values:[]V{v}},next:n}
    if prev==nil{t.table[idx]=entry}else{prev.next=entry}
    t.size++
    return none,true
}

// Actual mutable HashMap.getOrElseUpdate: hash/find before evaluating
// by-name default; preserve first hash over default and possible grow.
func(m *SourceMutableLookupMap[K,V])GetOrElseUpdate(k K,defaultValue func()(V,bool))(v V,known bool){
    if m==nil||m.table==nil||defaultValue==nil{return v,false}
    t:=m.table
    raw,known:=t.keys.hash(k);if !known{return v,false}
    h:=mutableImprove(raw);idx:=t.bucket(h)
    n,known:=t.find(k,h,idx);if !known{return v,false}
    if n!=nil{
        if n.vector==nil||len(n.vector.values)!=1{return v,false}
        return n.vector.values[0],true
    }
    table0:=&t.table[0]
    v,known=defaultValue();if !known{return v,false}
    if t.size+1>=t.threshold{t.grow()}
    if table0!=&t.table[0]{idx=t.bucket(h)}
    if !t.put(k,h,idx,&groupVector[V]{values:[]V{v}}){return v,false}
    return v,true
}

// Original fresh Tuple2 from mutable HashMap iterator/foreach.
// Exposed only as read-only key/value demand, never a mutable map node.
type SourceMutableMapPair[K,V any] struct{key K; value V}
func(p *SourceMutableMapPair[K,V])Key()K{return p.key}
func(p *SourceMutableMapPair[K,V])Value()V{return p.value}

// Scala HashMapIterator captures length and advances node before caller demand.
type sourceMutableMapIterator[K,V any] struct{
    table *groupTable[K,V]
    i,length int
    node *groupNode[K,V]
}
func(m *SourceMutableLookupMap[K,V])iterator()(*sourceMutableMapIterator[K,V],bool){
    if m==nil||m.table==nil{return nil,false}
    if m.table.size==0{return &sourceMutableMapIterator[K,V]{},true}
    return &sourceMutableMapIterator[K,V]{table:m.table,length:len(m.table.table)},true
}
func(i *sourceMutableMapIterator[K,V])hasNext()bool{
    if i.node!=nil{return true}
    for i.i<i.length{
        n:=i.table.table[i.i];i.i++
        if n!=nil{i.node=n;return true}
    }
    return false
}
func(m *SourceMutableLookupMap[K,V])IteratePairs(f func(*SourceMutableMapPair[K,V])bool)bool{
    i,known:=m.iterator();if !known||f==nil{return false}
    for i.hasNext(){
        n:=i.node
        if n.vector==nil||len(n.vector.values)!=1{return false}
        pair:=&SourceMutableMapPair[K,V]{n.key,n.vector.values[0]}
        i.node=n.next
        if !f(pair){return false}
    }
    return true
}
func(m *SourceMutableLookupMap[K,V])IterateValues(f func(V)bool)bool{
    i,known:=m.iterator();if !known||f==nil{return false}
    for i.hasNext(){
        n:=i.node
        if n.vector==nil||len(n.vector.values)!=1{return false}
        value:=n.vector.values[0];i.node=n.next
        if !f(value){return false}
    }
    return true
}
// Actual HashMap.foreach retains initial length; Node.foreach reads
// next only after the fresh pair callback, unlike iterator.next.
func(m *SourceMutableLookupMap[K,V])ForEachPair(f func(*SourceMutableMapPair[K,V])bool)bool{
    if m==nil||m.table==nil||f==nil{return false}
    t:=m.table;length:=len(t.table)
    for i:=0;i<length;i++{
        for n:=t.table[i];n!=nil;n=n.next{
            if n.vector==nil||len(n.vector.values)!=1{return false}
            if !f(&SourceMutableMapPair[K,V]{n.key,n.vector.values[0]}){return false}
        }
    }
    return true
}

// Actual collection.MapOps.values fresh AbstractIterable view;
// retain receiver rather than materializing native values.
type SourceMutableMapValues[K,V any] struct{
    self *SourceMutableMapValues[K,V]
    m *SourceMutableLookupMap[K,V]
}
func(m *SourceMutableLookupMap[K,V])ValuesView()(*SourceMutableMapValues[K,V],bool){
    if m==nil||m.table==nil{return nil,false}
    w:=&SourceMutableMapValues[K,V]{m:m};w.self=w
    return w,true
}
func(w *SourceMutableMapValues[K,V])KnownSize()(int,bool){
    if w==nil||w.self!=w||w.m==nil||w.m.table==nil{return 0,false}
    return w.m.table.size,true
}
func(w *SourceMutableMapValues[K,V])ForEach(f func(V)bool)bool{
    if _,known:=w.KnownSize();!known{return false}
    return w.m.IterateValues(f)
}
// Actual HashMap.valuesIterator receiver and next chronology. A pull
// method retains iterator state; no mutable map node is exposed.
type SourceMutableValueIterator[K,V any] struct{
    self *SourceMutableValueIterator[K,V]
    it *sourceMutableMapIterator[K,V]
}
func(w *SourceMutableMapValues[K,V])Iterator()(*SourceMutableValueIterator[K,V],bool){
    if _,known:=w.KnownSize();!known{return nil,false}
    i,known:=w.m.iterator();if !known{return nil,false}
    out:=&SourceMutableValueIterator[K,V]{it:i};out.self=out
    return out,true
}
func(i *SourceMutableValueIterator[K,V])Next()(v V,present,known bool){
    if i==nil||i.self!=i||i.it==nil{return v,false,false}
    if !i.it.hasNext(){return v,false,true}
    n:=i.it.node
    if n.vector==nil||len(n.vector.values)!=1{return v,false,false}
    v=n.vector.values[0];i.it.node=n.next
    return v,true,true
}

// Actual mutable.HashMap.size for selected source Map.from isEmpty.
func(m *SourceMutableLookupMap[K,V])Size()(int,bool){if m==nil||m.table==nil{return 0,false};return m.table.size,true}
