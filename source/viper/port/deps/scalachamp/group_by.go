// Source: Scala 2.13.18 mutable.HashMap.scala and Iterable.scala groupBy.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
// Dormant insertion-only mutable grouping and immutable emission.
package scalachamp

import "gobra-direct/viper/rt"

type groupVector[V any] struct { values []V }
type groupNode[K,V any] struct {
    key K
    hash int32
    vector *groupVector[V]
    next *groupNode[K,V]
}
type groupTable[K,V any] struct {
    table []*groupNode[K,V]
    threshold,size int
    keys *Ops[K]
}
func mutableImprove(raw uint32) int32 {return int32(raw^(raw>>16))}
func (m *groupTable[K,V]) bucket(h int32) int {return int(uint32(h)&uint32(len(m.table)-1))}
func (m *groupTable[K,V]) find(k K,h int32,i int) (*groupNode[K,V],bool) {
    for n:=m.table[i];n!=nil;n=n.next{
        if n.hash==h{
            eq,ok:=m.keys.equal(k,n.key);if !ok{return nil,false};if eq{return n,true}
        }
        if n.hash>h{return nil,true}
    }
    return nil,true
}
func (m *groupTable[K,V]) put(k K,h int32,i int,v *groupVector[V]) bool {
    var prev *groupNode[K,V]
    n:=m.table[i]
    for n!=nil&&n.hash<=h{
        if n.hash==h{
            eq,ok:=m.keys.equal(k,n.key);if !ok{return false}
            if eq{n.vector=v;return true}
        }
        prev,n=n,n.next
    }
    entry:=&groupNode[K,V]{key:k,hash:h,vector:v,next:n}
    if prev==nil{m.table[i]=entry}else{prev.next=entry}
    m.size++;return true
}
func (m *groupTable[K,V]) grow() {
    oldLen:=len(m.table)
    if oldLen==1<<30{panic(rt.NewRuntimeException("new HashMap table size -2147483648 exceeds maximum"))}
    newLen:=oldLen*2
    m.threshold=newLen-newLen/4
    table:=make([]*groupNode[K,V],newLen)
    if m.size==0{m.table=table;return}
    copy(table,m.table);m.table=table
    for i:=0;i<oldLen;i++{
        var low,lowTail,high,highTail *groupNode[K,V]
        for n:=m.table[i];n!=nil;{
            next:=n.next
            if uint32(n.hash)&uint32(oldLen)==0{
                if lowTail==nil{low=n}else{lowTail.next=n};lowTail=n
            }else{
                if highTail==nil{high=n}else{highTail.next=n};highTail=n
            }
            n=next
        }
        if lowTail!=nil{lowTail.next=nil};if highTail!=nil{highTail.next=nil}
        m.table[i]=low;m.table[i+oldLen]=high
    }
}
func (m *groupTable[K,V]) insert(k K,v V) bool {
    raw,ok:=m.keys.hash(k);if !ok{return false}
    h:=mutableImprove(raw);i:=m.bucket(h)
    n,ok:=m.find(k,h,i);if !ok{return false}
    if n!=nil{n.vector.values=append(n.vector.values,v);return true}
    // getOrElseUpdate constructs the new Vector builder then grows if needed,
    // and put0 searches again even if the table has not grown.
    vec:=&groupVector[V]{}
    if m.size+1>=m.threshold{m.grow();i=m.bucket(h)}
    if !m.put(k,h,i,vec){return false}
    vec.values=append(vec.values,v);return true
}
// GroupByVector evaluates fields and inserts in original vector order;
// a later unsupported operation does not publish a partially built map.
// In emission mutable iterator advances before immutable map Updated;
// the latter intentionally recomputes the original source key hash.
func GroupByVector[K,V any](values []V,ops *MapOps[K,[]V],key func(V)(K,bool)) (Map[K,[]V],bool) {
    if !ops.valid()||key==nil{return Map[K,[]V]{},false}
    m:=&groupTable[K,V]{table:make([]*groupNode[K,V],16),threshold:12,keys:ops.keys}
    for _,v:=range values{
        k,ok:=key(v);if !ok||!m.insert(k,v){return Map[K,[]V]{},false}
    }
    result,ok:=EmptyMap(ops,HashMapFactory);if !ok{return Map[K,[]V]{},false}
    for i:=0;i<len(m.table);i++{
        for n:=m.table[i];n!=nil;{
            k,vec:=n.key,n.vector;n=n.next
            owned:=append([]V(nil),vec.values...)
            result,ok=result.Updated(k,owned);if !ok{return Map[K,[]V]{},false}
        }
    }
    return result,true
}
