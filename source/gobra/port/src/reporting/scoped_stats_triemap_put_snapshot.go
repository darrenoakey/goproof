// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Source: Scala 2.13.18 TrieMap.scala:162–235,428–431,476–507,
// 557–581,654–668,696–711,886–911,994–1014,1052–1054,1070–1142.
// Actual StatsCollector.scala:59,61,204–237 only inserts/replaces
// String keys in memberMap, reverse map and nested viperMembers.
// This private carrier models the source successful put/get and
// readonly values-snapshot structure for those three maps under the
// enclosing real collector lock. It does not implement the general
// concurrent TrieMap protocol, tomb/remove/typeInfos or CAS scheduling.
package reporting

import (
    "math/bits"
    "gobra-direct/util"
)

// A source-equivalent successful linearized put retains previous
// snapshots by path-copying CNode arrays and collision List cells.
// The actual collector's lock would serialize the put publication;
// this dormant structure has no internal concurrent publication API.
type sourceStatsTrieMap[V any] struct{
    root *sourceStatsTrieBranch[V]
}
type sourceStatsTrieEntry[V any] struct{
    key string
    value V
    hc uint32
}
type sourceStatsTrieNode[V any] struct{
    singleton *sourceStatsTrieEntry[V]
    branch *sourceStatsTrieBranch[V]
    collision []sourceStatsTrieEntry[V] // source LNode list order
}
type sourceStatsTrieBranch[V any] struct{
    bitmap uint32
    array []sourceStatsTrieNode[V]
}

func newSourceStatsTrieMap[V any]()*sourceStatsTrieMap[V]{
    return &sourceStatsTrieMap[V]{root:new(sourceStatsTrieBranch[V])}
}

// TrieMap.MangledHashing(k.##) == scala.util.hashing.byteswap32;
// hashing/package.scala25–29. Not CHAMP's different improve function.
func sourceStatsTrieHash(key string)(uint32,bool){
    h,known:=util.ScalaUTF16StringHash(key)
    if !known{return 0,false}
    return bits.ReverseBytes32(h*0x9e3775cd)*0x9e3775cd,true
}
func sourceStatsTrieFlag(h uint32,lev uint)uint32{return 1<<((h>>lev)&0x1f)}
func sourceStatsTriePosition(bitmap,flag uint32)int{return bits.OnesCount32(bitmap&(flag-1))}

// CNode.dual: recurse for same 5-bit index; at level35 create
// LNode(x,y) in old-before-new order, even on a hash collision.
func sourceStatsTrieDual[V any](x,y *sourceStatsTrieEntry[V],lev uint)sourceStatsTrieNode[V]{
    if lev>=35{
        return sourceStatsTrieNode[V]{collision:[]sourceStatsTrieEntry[V]{*x,*y}}
    }
    xf,yf:=sourceStatsTrieFlag(x.hc,lev),sourceStatsTrieFlag(y.hc,lev)
    b:=&sourceStatsTrieBranch[V]{bitmap:xf|yf}
    if xf==yf{
        b.array=[]sourceStatsTrieNode[V]{sourceStatsTrieDual(x,y,lev+5)}
    }else{
        a,c:=sourceStatsTrieNode[V]{singleton:x},sourceStatsTrieNode[V]{singleton:y}
        if xf>yf{a,c=c,a}
        b.array=[]sourceStatsTrieNode[V]{a,c}
    }
    return sourceStatsTrieNode[V]{branch:b}
}

// LNode.inserted uses an accumulator built by prepending the traversed
// prefix; it does NOT preserve list encounter order on subsequent put.
// On a match retain the source existing key, then prepend new pair,
// reversed preceding prefix, unchanged suffix. On no match reverse
// the entire old list after the prepended new pair.
func sourceStatsTrieCollisionPut[V any](entries []sourceStatsTrieEntry[V],e sourceStatsTrieEntry[V])([]sourceStatsTrieEntry[V],V,bool){
    var old V
    match:=len(entries)
    for i,entry:=range entries{
        if entry.key==e.key{
            match=i
            old=entry.value
            e.key=entry.key
            break
        }
    }
    out:=make([]sourceStatsTrieEntry[V],0,len(entries)+1)
    out=append(out,e)
    for i:=match;i>0;i--{out=append(out,entries[i-1])}
    if match<len(entries){out=append(out,entries[match+1:]...)}
    return out,old,match<len(entries)
}

// Actual KEY_PRESENT_OR_ABSENT branch. Copy only the reached node array
// before publication. The old singleton key survives an equal-key put;
// LNode retains its old key and performs the source list update above.
func sourceStatsTriePut[V any](b *sourceStatsTrieBranch[V],e *sourceStatsTrieEntry[V],lev uint)(*sourceStatsTrieBranch[V],V,bool){
    var old V
    found:=false
    flag:=sourceStatsTrieFlag(e.hc,lev)
    pos:=sourceStatsTriePosition(b.bitmap,flag)
    out:=&sourceStatsTrieBranch[V]{bitmap:b.bitmap|flag}
    if b.bitmap&flag==0{
        out.array=make([]sourceStatsTrieNode[V],0,len(b.array)+1)
        out.array=append(out.array,b.array[:pos]...)
        out.array=append(out.array,sourceStatsTrieNode[V]{singleton:e})
        out.array=append(out.array,b.array[pos:]...)
        return out,old,false
    }
    out.array=append([]sourceStatsTrieNode[V](nil),b.array...)
    n:=b.array[pos]
    switch{
    case n.singleton!=nil:
        x:=n.singleton
        if x.hc==e.hc&&x.key==e.key{
            n.singleton=&sourceStatsTrieEntry[V]{key:x.key,value:e.value,hc:e.hc}
            old,found=x.value,true
        }else{n=sourceStatsTrieDual(x,e,lev+5)}
    case n.branch!=nil:
        n.branch,old,found=sourceStatsTriePut(n.branch,e,lev+5)
    default:
        n.collision,old,found=sourceStatsTrieCollisionPut(n.collision,*e)
    }
    out.array[pos]=n
    return out,old,found
}
func (m *sourceStatsTrieMap[V]) put(key string,value V)(V,bool,bool){
    var old V
    if m==nil||m.root==nil{return old,false,false}
    h,known:=sourceStatsTrieHash(key)
    if !known{return old,false,false}
    root,old,found:=sourceStatsTriePut(m.root,&sourceStatsTrieEntry[V]{key:key,value:value,hc:h},0)
    m.root=root
    return old,found,true
}

func sourceStatsTrieGet[V any](b *sourceStatsTrieBranch[V],key string,h uint32,lev uint)(V,bool){
    var absent V
    flag:=sourceStatsTrieFlag(h,lev)
    if b.bitmap&flag==0{return absent,false}
    n:=b.array[sourceStatsTriePosition(b.bitmap,flag)]
    switch{
    case n.singleton!=nil:
        e:=n.singleton
        if e.hc==h&&e.key==key{return e.value,true}
    case n.branch!=nil:return sourceStatsTrieGet(n.branch,key,h,lev+5)
    default:
        for _,e:=range n.collision{if e.key==key{return e.value,true}}
    }
    return absent,false
}
func (m *sourceStatsTrieMap[V]) get(key string)(V,bool,bool){
    var absent V
    if m==nil||m.root==nil{return absent,false,false}
    h,known:=sourceStatsTrieHash(key)
    if !known{return absent,false,false}
    value,found:=sourceStatsTrieGet(m.root,key,h,0)
    return value,found,true
}

// Source values takes an actual readOnlySnapshot. Its root occurrence
// is retained here while later successful puts publish fresh roots.
// Nested mutable values remain the very same value objects as original.
type sourceStatsTrieSnapshot[V any] struct{root *sourceStatsTrieBranch[V]}
func (m *sourceStatsTrieMap[V]) snapshot()(sourceStatsTrieSnapshot[V],bool){
    if m==nil||m.root==nil{return sourceStatsTrieSnapshot[V]{},false}
    return sourceStatsTrieSnapshot[V]{root:m.root},true
}
func sourceStatsTrieEach[V any](b *sourceStatsTrieBranch[V],f func(string,V)bool)bool{
    for _,n:=range b.array{
        switch{
        case n.singleton!=nil:if !f(n.singleton.key,n.singleton.value){return false}
        case n.branch!=nil:if !sourceStatsTrieEach(n.branch,f){return false}
        default:
            for _,e:=range n.collision{if !f(e.key,e.value){return false}}
        }
    }
    return true
}
func (s sourceStatsTrieSnapshot[V]) each(f func(string,V)bool)bool{
    return s.root!=nil&&f!=nil&&sourceStatsTrieEach(s.root,f)
}
