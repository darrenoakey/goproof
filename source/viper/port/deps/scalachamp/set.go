// Source: Scala 2.13.18 immutable Set.scala, HashSet.scala, ChampCommon.scala,
// collection Hashing.scala and StrictOptimizedIterableOps.scala.
// Upstream copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0
// https://www.apache.org/licenses/LICENSE-2.0
// Separate source-only substrate. No active collection or cache imports this package.
package scalachamp

import "math/bits"

// Ops carries independently reviewed Scala value-domain callbacks. A false
// known flag is technical unavailability, not unequal/zero hash. Callbacks
// must be pure and stable, equal values must have equal raw hashes, and Same
// denotes Scala reference identity (including predictable boxed primitives).
// Distinct Ops objects are not interchangeable for stored hashes.
type Ops[A any] struct {
    hash func(A)(uint32,bool)
    equal func(A,A)(bool,bool)
    same func(A,A)(bool,bool)
}
func NewOps[A any](hash func(A)(uint32,bool),equal,same func(A,A)(bool,bool)) (*Ops[A],bool) {
    if hash==nil || equal==nil || same==nil { return nil,false }
    return &Ops[A]{hash:hash,equal:equal,same:same},true
}
func (o *Ops[A]) valid() bool { return o!=nil && o.hash!=nil && o.equal!=nil && o.same!=nil }

type Factory uint8
const (
    SetFactory Factory=iota
    HashSetFactory
)

// Set is an immutable snapshot. hashed records the actual Scala factory,
// not cardinality: filtered/promoted HashSet stays a HashSet even when empty.
type Set[A any] struct {
    ops *Ops[A]
    hashed bool
    small []A
    root *node[A]
}
func Empty[A any](ops *Ops[A],factory Factory) (Set[A],bool) {
    if !ops.valid() || (factory!=SetFactory && factory!=HashSetFactory) { return Set[A]{},false }
    return Set[A]{ops:ops,hashed:factory==HashSetFactory},true
}
// Valid reports collection admission; the zero Go Set is not Scala Set.empty.
func (s Set[A]) Valid() bool { return s.ops.valid() }

// Len and Factory are representation metadata for a previously admitted Set.
func (s Set[A]) Len() int { if s.hashed { return nodeSize(s.root) }; return len(s.small) }
func (s Set[A]) Factory() Factory { if s.hashed { return HashSetFactory };return SetFactory }

// Scala's Hashing.improve and five-bit Node.maskFrom/indexFrom.
func improve(raw uint32) uint32 {
    v:=raw+ ^(raw<<9)
    v^=v>>14
    v+=v<<4
    return v^(v>>10)
}
func slot(hash uint32,shift uint) uint32 { return uint32(1) << ((hash>>shift)&31) }
func index(bitmap,bit uint32) int { return bits.OnesCount32(bitmap&(bit-1)) }

type item[A any] struct { value A; raw uint32 }
// The Scala content array stores payloads forward and child references in
// reverse physical order. Separate slices encode the same logical indices.
// A collision contains at least two entries with the same improved hash.
type node[A any] struct {
    dataMap,nodeMap uint32
    data []item[A]
    children []*node[A]
    collision bool
    collisionHash uint32
    size int
    cached uint32 // sum of improved key hashes, 32-bit wrapping as in Scala
}
func nodeSize[A any](n *node[A]) int { if n==nil{return 0};return n.size }
func bitmapNode[A any](dm,nm uint32,data []item[A],children []*node[A]) *node[A] {
    if len(data)==0 && len(children)==0 { return nil }
    n:=&node[A]{dataMap:dm,nodeMap:nm,data:data,children:children,size:len(data)}
    for _,d:=range data { n.cached+=improve(d.raw) }
    for _,c:=range children { n.size+=c.size;n.cached+=c.cached }
    return n
}
func collisionNode[A any](data []item[A],hash uint32) *node[A] {
    return &node[A]{data:data,collision:true,collisionHash:hash,size:len(data),cached:uint32(len(data))*hash}
}
func insertAt[T any](xs []T,i int,x T) []T {
    r:=make([]T,len(xs)+1);copy(r,xs[:i]);r[i]=x;copy(r[i+1:],xs[i:]);return r
}
func removeAt[T any](xs []T,i int) []T {
    r:=make([]T,len(xs)-1);copy(r,xs[:i]);copy(r[i:],xs[i+1:]);return r
}
func replaceAt[T any](xs []T,i int,x T) []T {
    r:=append([]T(nil),xs...);r[i]=x;return r
}
func singleton[A any](d item[A],shift uint) *node[A] { return bitmapNode(slot(improve(d.raw),shift),0,[]item[A]{d},nil) }

// mergeInline is the source mergeTwoKeyValPairs: resolve differing prefix
// bits on this level, otherwise descend, and finally preserve collision order.
func mergeInline[A any](a,b item[A],shift uint) (*node[A],bool) {
    ah,bh:=improve(a.raw),improve(b.raw)
    if shift>=32 {
        if ah!=bh || a.raw!=b.raw { return nil,false }
        return collisionNode([]item[A]{a,b},ah),true
    }
    ab,bb:=slot(ah,shift),slot(bh,shift)
    if ab!=bb {
        d:=[]item[A]{a,b}
        if ab>bb { d[0],d[1]=d[1],d[0] }
        return bitmapNode(ab|bb,0,d,nil),true
    }
    child,ok:=mergeInline(a,b,shift+5)
    if !ok { return nil,false }
    return bitmapNode(0,ab,nil,[]*node[A]{child}),true
}
func containsNode[A any](n *node[A],ops *Ops[A],d item[A],shift uint) (bool,bool) {
    if n==nil { return false,true }
    hash:=improve(d.raw)
    if n.collision {
        if n.collisionHash!=hash { return false,true }
        for _,old:=range n.data { eq,ok:=ops.equal(old.value,d.value);if !ok||eq{return eq,ok} }
        return false,true
    }
    bit:=slot(hash,shift)
    if n.dataMap&bit!=0 {
        old:=n.data[index(n.dataMap,bit)]
        if old.raw!=d.raw { return false,true }
        return ops.equal(d.value,old.value)
    }
    if n.nodeMap&bit!=0 { return containsNode(n.children[index(n.nodeMap,bit)],ops,d,shift+5) }
    return false,true
}

// updated reproduces both immutable BitmapIndexedSetNode.updated and the
// source HashSetBuilder.update. The builder overwrites the equal slot in a
// collision vector; immutable incl instead preserves the first representative.
// Structural sharing gives the same persistent prior snapshots without the
// Scala builder's private shallow mutation or release fences.
func updated[A any](n *node[A],ops *Ops[A],d item[A],shift uint,builder bool) (*node[A],bool) {
    if n==nil { return singleton(d,shift),true }
    hash:=improve(d.raw)
    if n.collision {
        if n.collisionHash!=hash || n.data[0].raw!=d.raw { return nil,false }
        for i,old:=range n.data {
            // HashSetBuilder uses content.indexOf(incoming); immutable
            // collision containment tests the stored representative first.
            var eq,ok bool
            if builder { eq,ok=ops.equal(d.value,old.value) } else { eq,ok=ops.equal(old.value,d.value) }
            if !ok { return nil,false }
            if eq {
                if !builder { return n,true }
                return collisionNode(replaceAt(n.data,i,d),hash),true
            }
        }
        return collisionNode(insertAt(n.data,len(n.data),d),hash),true
    }
    bit:=slot(hash,shift)
    if n.dataMap&bit!=0 {
        i:=index(n.dataMap,bit);old:=n.data[i]
        if !builder {
            same,ok:=ops.same(old.value,d.value)
            if !ok{return nil,false};if same{return n,true}
        }
        if old.raw==d.raw {
            eq,ok:=ops.equal(old.value,d.value)
            if !ok{return nil,false};if eq{return n,true}
        }
        child,ok:=mergeInline(old,d,shift+5)
        if !ok{return nil,false}
        return bitmapNode(n.dataMap^bit,n.nodeMap|bit,removeAt(n.data,i),insertAt(n.children,index(n.nodeMap,bit),child)),true
    }
    if n.nodeMap&bit!=0 {
        i:=index(n.nodeMap,bit);old:=n.children[i]
        child,ok:=updated(old,ops,d,shift+5,builder)
        if !ok{return nil,false};if child==old{return n,true}
        return bitmapNode(n.dataMap,n.nodeMap,n.data,replaceAt(n.children,i,child)),true
    }
    return bitmapNode(n.dataMap|bit,n.nodeMap,insertAt(n.data,index(n.dataMap,bit),d),n.children),true
}

// ChampBaseIterator: logical payload order, then child order. Stopping a
// visitor does not visit a subsequent node or payload.
func visitNode[A any](n *node[A],f func(item[A])bool) bool {
    if n==nil{return true}
    for _,d:=range n.data { if !f(d){return false} }
    for _,c:=range n.children { if !visitNode(c,f){return false} }
    return true
}
func (s Set[A]) Each(f func(A)bool) bool {
    if !s.Valid() || f==nil{return false}
    if s.hashed { return visitNode(s.root,func(d item[A])bool{return f(d.value)}) }
    for _,v:=range s.small { if !f(v){return false} }
    return true
}
func (s Set[A]) Elements() ([]A,bool) {
    if !s.Valid(){return nil,false}
    out:=make([]A,0,s.Len())
    if !s.Each(func(v A)bool{out=append(out,v);return true}){return nil,false}
    return out,true
}
func (s Set[A]) Contains(v A) (bool,bool) {
    if !s.Valid(){return false,false}
    if !s.hashed {
        for _,old:=range s.small { eq,ok:=s.ops.equal(v,old);if !ok||eq{return eq,ok} }
        return false,true
    }
    raw,ok:=s.ops.hash(v);if !ok{return false,false}
    return containsNode(s.root,s.ops,item[A]{v,raw},0)
}
func (s Set[A]) putHash(v A,builder bool) (Set[A],bool) {
    raw,ok:=s.ops.hash(v);if !ok{return Set[A]{},false}
    return s.putItem(item[A]{v,raw},builder)
}
func (s Set[A]) putItem(d item[A],builder bool) (Set[A],bool) {
    n,ok:=updated(s.root,s.ops,d,0,builder);if !ok{return Set[A]{},false}
    s.root=n;return s,true
}
func (s Set[A]) add(v A,builder bool) (Set[A],bool) {
    if !s.Valid(){return Set[A]{},false}
    if s.hashed{return s.putHash(v,builder)}
    already,ok:=s.Contains(v);if !ok{return Set[A]{},false};if already{return s,true}
    if len(s.small)<4 { s.small=insertAt(s.small,len(s.small),v);return s,true }
    // Source Set4.incl and SetBuilderImpl fifth-distinct promotion differ
    // in whether they invoke immutable incl or the HashSetBuilder update.
    promoted:=Set[A]{ops:s.ops,hashed:true}
    for _,old:=range s.small {
        promoted,ok=promoted.putHash(old,builder);if !ok{return Set[A]{},false}
    }
    return promoted.putHash(v,builder)
}
func (s Set[A]) Add(v A) (Set[A],bool) { return s.add(v,false) }

// filterNode follows filterImpl bit traversal, which is NOT iterator order
// in a bitmap containing both a payload and a child. A singleton filtered
// child is inlined at the parent's bit; nonempty collision vectors retain order.
func filterNode[A any](n *node[A],pred func(A)(bool,bool),flipped bool) (*node[A],bool) {
    if n==nil{return nil,true}
    if n.collision {
        var kept []item[A]
        for _,d:=range n.data {
            pass,ok:=pred(d.value);if !ok{return nil,false};if pass!=flipped{kept=append(kept,d)}
        }
        switch len(kept) {
        case 0:return nil,true
        case 1:return singleton(kept[0],0),true
        default:if len(kept)==n.size{return n,true};return collisionNode(kept,n.collisionHash),true
        }
    }
    var dm,nm uint32
    var data []item[A]
    var children []*node[A]
    for all:=n.dataMap|n.nodeMap;all!=0;all&=all-1 {
        bit:=all & (0-all)
        if n.dataMap&bit!=0 {
            d:=n.data[index(n.dataMap,bit)]
            pass,ok:=pred(d.value);if !ok{return nil,false}
            if pass!=flipped{dm|=bit;data=append(data,d)}
        } else {
            c,ok:=filterNode(n.children[index(n.nodeMap,bit)],pred,flipped);if !ok{return nil,false}
            switch nodeSize(c) {
            case 0:
            case 1:dm|=bit;data=append(data,c.data[0])
            default:nm|=bit;children=append(children,c)
            }
        }
    }
    next:=bitmapNode(dm,nm,data,children)
    if nodeSize(next)==n.size{return n,true}
    return next,true
}
func (s Set[A]) Filter(pred func(A)(bool,bool),flipped bool) (Set[A],bool) {
    if !s.Valid()||pred==nil{return Set[A]{},false}
    if s.hashed {
        n,ok:=filterNode(s.root,pred,flipped);if !ok{return Set[A]{},false};s.root=n;return s,true
    }
    var kept []A
    for _,v:=range s.small { pass,ok:=pred(v);if !ok{return Set[A]{},false};if pass!=flipped{kept=append(kept,v)} }
    if len(kept)!=len(s.small){s.small=kept}
    return s,true
}

// Builder can be reused after Result; persistent snapshots remain unchanged.
// Generic SetBuilder switches to HashSetBuilder once and clears to its original
// factory. False technical return leaves the admitted builder state unchanged.
type Builder[A any] struct { initial Factory; state Set[A] }
func NewBuilder[A any](ops *Ops[A],factory Factory) (*Builder[A],bool) {
    s,ok:=Empty(ops,factory);if !ok{return nil,false};return &Builder[A]{initial:factory,state:s},true
}
func (b *Builder[A]) Result() Set[A] { if b==nil{return Set[A]{}};return b.state }
func (b *Builder[A]) Clear() bool {
    if b==nil||!b.state.Valid(){return false};s,ok:=Empty(b.state.ops,b.initial);if ok{b.state=s};return ok
}
func (b *Builder[A]) Add(v A) bool {
    if b==nil{return false};s,ok:=b.state.add(v,true);if ok{b.state=s};return ok
}
func (b *Builder[A]) AddValues(vs []A) bool {
    if b==nil||!b.state.Valid(){return false};s:=b.state
    for _,v:=range vs { var ok bool;s,ok=s.add(v,true);if !ok{return false} }
    b.state=s;return true
}
func (b *Builder[A]) AddSet(xs Set[A]) bool {
    if b==nil||!b.state.Valid()||!xs.Valid()||xs.ops!=b.state.ops{return false}
    s:=b.state
    // HashSetBuilder.addAll(HashSet) uses the stored original hashes.
    // A generic SetBuilder that starts compact takes its ordinary per-item
    // addOne path for the entire input, even if it promotes mid-iteration.
    if s.hashed&&xs.hashed {
        ok:=visitNode(xs.root,func(d item[A])bool{var yes bool;s,yes=s.putItem(d,true);return yes})
        if !ok{return false}
    } else {
        ok:=xs.Each(func(v A)bool{var yes bool;s,yes=s.add(v,true);return yes})
        if !ok{return false}
    }
    b.state=s;return true
}

// Batch represents either an owned ordered Vector of values or one Set in
// the destination key domain. No unknown IterableOnce representation is assumed.
type Batch[A any] struct { values []A; set Set[A]; isSet bool }
func Values[A any](xs []A) Batch[A] { return Batch[A]{values:append([]A(nil),xs...)} }
func FromSet[A any](s Set[A]) Batch[A] { return Batch[A]{set:s,isSet:true} }
func FlatMap[A,B any](src Set[A],ops *Ops[B],f func(A)(Batch[B],bool)) (Set[B],bool) {
    if !src.Valid()||f==nil{return Set[B]{},false}
    // StrictOptimizedIterableOps obtains the builder from the source's
    // iterableFactory, not from its present length or transformed cardinality.
    b,ok:=NewBuilder(ops,src.Factory());if !ok{return Set[B]{},false}
    if !src.Each(func(v A)bool{
        batch,known:=f(v);if !known{return false}
        if batch.isSet{return b.AddSet(batch.set)}
        return b.AddValues(batch.values)
    }){return Set[B]{},false}
    return b.Result(),true
}
