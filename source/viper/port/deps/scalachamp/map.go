// Source: Scala 2.13.18 immutable HashMap.scala and Map.scala,
// ChampCommon.scala and collection Hashing.scala.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
// Dormant source substrate; no active Map or proof collection imports this file.
package scalachamp

type MapFactory uint8
const (
    SmallMapFactory MapFactory=iota
    HashMapFactory
)

// MapEntry is a source Tuple2 binding; key representative is observable.
type MapEntry[K,V any] struct { Key K; Value V }
type mapItem[K,V any] struct { entry MapEntry[K,V]; raw uint32 }
type mapNode[K,V any] struct {
    dataMap,nodeMap uint32
    data []mapItem[K,V]
    children []*mapNode[K,V]
    collision bool
    collisionHash uint32
    size int
    cached uint32
}

// MapOps separates source key hash/equality/identity from value reference
// identity. In particular Scala HashMap.updated does not compare values by
// structural equality when deciding whether to retain an existing binding.
type MapOps[K,V any] struct { keys *Ops[K]; sameValue func(V,V)(bool,bool) }
func NewMapOps[K,V any](keys *Ops[K],sameValue func(V,V)(bool,bool)) (*MapOps[K,V],bool) {
    if !keys.valid()||sameValue==nil{return nil,false}
    return &MapOps[K,V]{keys:keys,sameValue:sameValue},true
}
func (o *MapOps[K,V]) valid() bool { return o!=nil&&o.keys.valid()&&o.sameValue!=nil }

type Map[K,V any] struct {
    ops *MapOps[K,V]
    hashed bool
    small []MapEntry[K,V]
    root *mapNode[K,V]
}
func EmptyMap[K,V any](ops *MapOps[K,V],factory MapFactory) (Map[K,V],bool) {
    if !ops.valid()||(factory!=SmallMapFactory&&factory!=HashMapFactory){return Map[K,V]{},false}
    return Map[K,V]{ops:ops,hashed:factory==HashMapFactory},true
}
func (m Map[K,V]) Valid() bool {return m.ops.valid()}
// Len and Factory are metadata only for an admitted Map.
func (m Map[K,V]) Len() int {if m.hashed{return mapSize(m.root)};return len(m.small)}
func (m Map[K,V]) Factory() MapFactory {if m.hashed{return HashMapFactory};return SmallMapFactory}
func mapSize[K,V any](n *mapNode[K,V]) int {if n==nil{return 0};return n.size}
func mapBitmap[K,V any](dm,nm uint32,ds []mapItem[K,V],cs []*mapNode[K,V]) *mapNode[K,V] {
    if len(ds)==0&&len(cs)==0{return nil}
    n:=&mapNode[K,V]{dataMap:dm,nodeMap:nm,data:ds,children:cs,size:len(ds)}
    for _,d:=range ds{n.cached+=improve(d.raw)}
    for _,c:=range cs{n.size+=c.size;n.cached+=c.cached}
    return n
}
func mapCollision[K,V any](ds []mapItem[K,V],h uint32) *mapNode[K,V] {
    return &mapNode[K,V]{data:ds,collision:true,collisionHash:h,size:len(ds),cached:uint32(len(ds))*h}
}
func mapSingleton[K,V any](d mapItem[K,V],shift uint) *mapNode[K,V] {
    return mapBitmap(slot(improve(d.raw),shift),0,[]mapItem[K,V]{d},nil)
}
func mapMerge[K,V any](a,b mapItem[K,V],shift uint) (*mapNode[K,V],bool) {
    ah,bh:=improve(a.raw),improve(b.raw)
    if shift>=32{
        if ah!=bh||a.raw!=b.raw{return nil,false}
        return mapCollision([]mapItem[K,V]{a,b},ah),true
    }
    ab,bb:=slot(ah,shift),slot(bh,shift)
    if ab!=bb{
        ds:=[]mapItem[K,V]{a,b}
        if ab>bb{ds[0],ds[1]=ds[1],ds[0]}
        return mapBitmap(ab|bb,0,ds,nil),true
    }
    child,ok:=mapMerge(a,b,shift+5);if !ok{return nil,false}
    return mapBitmap(0,ab,nil,[]*mapNode[K,V]{child}),true
}
// HashCollisionMapNode.indexOf tests the stored key first, for lookup,
// immutable update AND builder update (unlike HashSetBuilder).
func mapCollisionIndex[K,V any](n *mapNode[K,V],ops *MapOps[K,V],k K) (int,bool) {
    for i,d:=range n.data{
        eq,ok:=ops.keys.equal(d.entry.Key,k);if !ok{return -1,false};if eq{return i,true}
    }
    return -1,true
}
// Bitmap get checks queried key equality without the raw hash check;
// containsKey has that additional check. Both use queried key first.
func mapLookup[K,V any](n *mapNode[K,V],ops *MapOps[K,V],k K,raw uint32,shift uint,contains bool) (MapEntry[K,V],bool,bool) {
    var zero MapEntry[K,V]
    if n==nil{return zero,false,true}
    h:=improve(raw)
    if n.collision{
        if n.collisionHash!=h{return zero,false,true}
        i,ok:=mapCollisionIndex(n,ops,k);if !ok{return zero,false,false}
        if i<0{return zero,false,true};return n.data[i].entry,true,true
    }
    bit:=slot(h,shift)
    if n.dataMap&bit!=0{
        d:=n.data[index(n.dataMap,bit)]
        if contains&&d.raw!=raw{return zero,false,true}
        eq,ok:=ops.keys.equal(k,d.entry.Key);if !ok{return zero,false,false};if !eq{return zero,false,true}
        return d.entry,true,true
    }
    if n.nodeMap&bit!=0{return mapLookup(n.children[index(n.nodeMap,bit)],ops,k,raw,shift+5,contains)}
    return zero,false,true
}
// mapUpdated preserves the source's deliberately different key-representative
// behavior: bitmap duplicate updates retain old key; collision immutable
// update retains old binding if value reference is identical; collision builder
// always replaces tuple with incoming key and value.
func mapUpdated[K,V any](n *mapNode[K,V],ops *MapOps[K,V],d mapItem[K,V],shift uint,builder bool) (*mapNode[K,V],bool) {
    if n==nil{return mapSingleton(d,shift),true}
    h:=improve(d.raw)
    if n.collision{
        if n.collisionHash!=h||n.data[0].raw!=d.raw{return nil,false}
        i,ok:=mapCollisionIndex(n,ops,d.entry.Key);if !ok{return nil,false}
        if i<0{return mapCollision(insertAt(n.data,len(n.data),d),h),true}
        if !builder{
            same,known:=ops.sameValue(n.data[i].entry.Value,d.entry.Value);if !known{return nil,false};if same{return n,true}
        }
        return mapCollision(replaceAt(n.data,i,d),h),true
    }
    bit:=slot(h,shift)
    if n.dataMap&bit!=0{
        i:=index(n.dataMap,bit);old:=n.data[i]
        if old.raw==d.raw{
            eq,ok:=ops.keys.equal(old.entry.Key,d.entry.Key);if !ok{return nil,false}
            if eq{
                if !builder{
                    same,known:=ops.keys.same(old.entry.Key,d.entry.Key);if !known{return nil,false}
                    if same{
                        same,known=ops.sameValue(old.entry.Value,d.entry.Value);if !known{return nil,false};if same{return n,true}
                    }
                }
                old.entry.Value=d.entry.Value
                return mapBitmap(n.dataMap,n.nodeMap,replaceAt(n.data,i,old),n.children),true
            }
        }
        child,ok:=mapMerge(old,d,shift+5);if !ok{return nil,false}
        return mapBitmap(n.dataMap^bit,n.nodeMap|bit,removeAt(n.data,i),insertAt(n.children,index(n.nodeMap,bit),child)),true
    }
    if n.nodeMap&bit!=0{
        i:=index(n.nodeMap,bit);old:=n.children[i]
        child,ok:=mapUpdated(old,ops,d,shift+5,builder);if !ok{return nil,false};if child==old{return n,true}
        return mapBitmap(n.dataMap,n.nodeMap,n.data,replaceAt(n.children,i,child)),true
    }
    return mapBitmap(n.dataMap|bit,n.nodeMap,insertAt(n.data,index(n.dataMap,bit),d),n.children),true
}
func visitMap[K,V any](n *mapNode[K,V],f func(mapItem[K,V])bool) bool {
    if n==nil{return true}
    for _,d:=range n.data{if !f(d){return false}}
    for _,c:=range n.children{if !visitMap(c,f){return false}}
    return true
}
func (m Map[K,V]) Each(f func(MapEntry[K,V])bool) bool {
    if !m.Valid()||f==nil{return false}
    if m.hashed{return visitMap(m.root,func(d mapItem[K,V])bool{return f(d.entry)})}
    for _,d:=range m.small{if !f(d){return false}}
    return true
}
func (m Map[K,V]) Entries() ([]MapEntry[K,V],bool) {
    if !m.Valid(){return nil,false}
    out:=make([]MapEntry[K,V],0,m.Len())
    if !m.Each(func(d MapEntry[K,V])bool{out=append(out,d);return true}){return nil,false}
    return out,true
}
func (m Map[K,V]) smallIndex(k K) (int,bool) {
    for i,d:=range m.small{
        eq,ok:=m.ops.keys.equal(k,d.Key);if !ok{return -1,false};if eq{return i,true}
    }
    return -1,true
}
func (m Map[K,V]) lookup(k K,contains bool) (MapEntry[K,V],bool,bool) {
    var zero MapEntry[K,V]
    if !m.Valid(){return zero,false,false}
    if !m.hashed{
        i,ok:=m.smallIndex(k);if !ok{return zero,false,false}
        if i<0{return zero,false,true};return m.small[i],true,true
    }
    raw,ok:=m.ops.keys.hash(k);if !ok{return zero,false,false}
    return mapLookup(m.root,m.ops,k,raw,0,contains)
}
// Get returns (value, found, known); absent is distinct from unknown.
func (m Map[K,V]) Get(k K) (V,bool,bool) {d,found,ok:=m.lookup(k,false);return d.Value,found,ok}
func (m Map[K,V]) Contains(k K) (bool,bool) {_,found,ok:=m.lookup(k,true);return found,ok}
func (m Map[K,V]) GetOrElse(k K,otherwise func()(V,bool)) (V,bool) {
    var zero V
    if otherwise==nil{return zero,false}
    v,found,ok:=m.Get(k);if !ok{return zero,false};if found{return v,true}
    return otherwise()
}
func (m Map[K,V]) putItem(d mapItem[K,V],builder bool) (Map[K,V],bool) {
    n,ok:=mapUpdated(m.root,m.ops,d,0,builder);if !ok{return Map[K,V]{},false}
    m.root=n;return m,true
}
func (m Map[K,V]) putHash(d MapEntry[K,V],builder bool) (Map[K,V],bool) {
    raw,ok:=m.ops.keys.hash(d.Key);if !ok{return Map[K,V]{},false}
    return m.putItem(mapItem[K,V]{entry:d,raw:raw},builder)
}
func (m Map[K,V]) updated(d MapEntry[K,V],builder bool) (Map[K,V],bool) {
    if !m.Valid(){return Map[K,V]{},false}
    if m.hashed{return m.putHash(d,builder)}
    // MapBuilderImpl at Map4 calls contains before updated when present.
    if builder&&len(m.small)==4{
        i,ok:=m.smallIndex(d.Key);if !ok{return Map[K,V]{},false}
        if i<0{return m.promote(d,true)}
    }
    i,ok:=m.smallIndex(d.Key);if !ok{return Map[K,V]{},false}
    if i>=0{
        old:=m.small[i];old.Value=d.Value;m.small=replaceAt(m.small,i,old)
        return m,true
    }
    if len(m.small)<4{m.small=insertAt(m.small,len(m.small),d);return m,true}
    return m.promote(d,builder)
}
func (m Map[K,V]) promote(d MapEntry[K,V],builder bool) (Map[K,V],bool) {
    promoted:=Map[K,V]{ops:m.ops,hashed:true}
    for _,old:=range m.small{
        var ok bool;promoted,ok=promoted.putHash(old,builder);if !ok{return Map[K,V]{},false}
    }
    return promoted.putHash(d,builder)
}
func (m Map[K,V]) Updated(k K,v V) (Map[K,V],bool) {return m.updated(MapEntry[K,V]{k,v},false)}

// MapBuilderImpl / HashMapBuilder: immutable snapshots avoid the source's
// private mutable node aliasing while preserving existing bindings and order.
// Technical refusal rolls back the whole explicit ordered input batch.
type MapBuilder[K,V any] struct {initial MapFactory;state Map[K,V]}
func NewMapBuilder[K,V any](ops *MapOps[K,V],factory MapFactory) (*MapBuilder[K,V],bool) {
    m,ok:=EmptyMap(ops,factory);if !ok{return nil,false};return &MapBuilder[K,V]{initial:factory,state:m},true
}
func (b *MapBuilder[K,V]) Result() Map[K,V] {if b==nil{return Map[K,V]{}};return b.state}
func (b *MapBuilder[K,V]) Clear() bool {
    if b==nil||!b.state.Valid(){return false}
    m,ok:=EmptyMap(b.state.ops,b.initial);if ok{b.state=m};return ok
}
func (b *MapBuilder[K,V]) Add(k K,v V) bool {
    if b==nil{return false}
    m,ok:=b.state.updated(MapEntry[K,V]{k,v},true);if ok{b.state=m};return ok
}
func (b *MapBuilder[K,V]) AddEntries(xs []MapEntry[K,V]) bool {
    if b==nil||!b.state.Valid(){return false}
    m:=b.state
    for _,d:=range xs{var ok bool;m,ok=m.updated(d,true);if !ok{return false}}
    b.state=m;return true
}
func (b *MapBuilder[K,V]) AddMap(xs Map[K,V]) bool {
    if b==nil||!b.state.Valid()||!xs.Valid()||b.state.ops!=xs.ops{return false}
    m:=b.state
    // HashMapBuilder.addAll(HashMap) uses existing original hashes; a compact
    // builder uses per-entry addOne for the whole input even if it promotes.
    if m.hashed&&xs.hashed{
        if !visitMap(xs.root,func(d mapItem[K,V])bool{var ok bool;m,ok=m.putItem(d,true);return ok}){return false}
    }else{
        if !xs.Each(func(d MapEntry[K,V])bool{var ok bool;m,ok=m.updated(d,true);return ok}){return false}
    }
    b.state=m;return true
}
// Map.from returns compact empty first, then known nonempty immutable
// HashMap/Map1-4 unchanged. Explicit HashMap.from retains the hash factory.
func MapFrom[K,V any](src Map[K,V],factory MapFactory) (Map[K,V],bool) {
    if !src.Valid()||(factory!=SmallMapFactory&&factory!=HashMapFactory){return Map[K,V]{},false}
    if factory==SmallMapFactory&&src.Len()==0{return EmptyMap(src.ops,SmallMapFactory)}
    if factory==SmallMapFactory||src.hashed{return src,true}
    b,ok:=NewMapBuilder(src.ops,factory);if !ok||!b.AddMap(src){return Map[K,V]{},false}
    return b.Result(),true
}

// MapBuilderImpl.getOrElse (Map.scala666-668), HashMapBuilder.getOrElse
// (HashMap.scala2238-2243), selected non-publishing lookup. The hashed
// empty builder returns the default before hashing; absent and unknown
// remain distinguished. No builder Result is demanded in this operation.
func(b *MapBuilder[K,V]) GetBeforeResult(k K)(V,bool,bool){
    var zero V
    if b==nil||!b.state.Valid(){return zero,false,false}
    if b.state.Len()==0{return zero,false,true}
    return b.state.Get(k)
}
