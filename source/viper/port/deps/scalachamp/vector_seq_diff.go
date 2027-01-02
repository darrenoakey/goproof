// Source: Scala 2.13.18 collection.StrictOptimizedSeqOps.scala:74-90,
// Seq.scala:967-975, mutable.HashMap.scala:130-180,238-259,
// immutable.Vector.scala:116-128,1701+,1891+.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
//
// Dormant actual source Vector Seq.diff over already retained element
// projections, with explicit result factory branch (not inferred identity).
package scalachamp

// VectorDiffResult communicates the source result factory. Native internal
// Program.Members currently projects a Vector to a slice; no source
// trie shape or Java object identity is inferred from that slice.
type VectorDiffResult uint8
const (
    VectorDiffReuseLeft VectorDiffResult = iota
    VectorDiffCanonicalEmpty
    VectorDiffFresh
)

// The concrete mutable.HashMap.updateWith is selected by Seq.occCounts
// (new mutable.HashMap, not a subclass). Compute one hash, search the
// actual signed-hash bucket order with incoming == existing, capture
// previous node, then apply the remapping callback exactly once.
func occurrenceUpdateWith[A any](m *groupTable[A,int32],key A,
    remap func(prior int32,found bool)(next int32,keep bool),
)bool{
    raw,known:=m.keys.hash(key);if !known{return false}
    h:=mutableImprove(raw)
    i:=m.bucket(h)
    var prev,found *groupNode[A,int32]
    for n:=m.table[i];n!=nil;n=n.next{
        if h==n.hash{
            eq,known:=m.keys.equal(key,n.key);if !known{return false}
            if eq{found=n;break}
        }
        if n.next==nil||n.hash>h{break}
        prev=n
    }
    var prior int32
    if found!=nil{
        if found.vector==nil||len(found.vector.values)!=1{return false}
        prior=found.vector.values[0]
    }
    next,keep:=remap(prior,found!=nil)
    if found==nil{
        if !keep{return true} // (None,None): do nothing
        // (None,Some): grow only if inserting; the same computed hash
        // is passed to put0, which performs the actual second scan.
        if m.size+1>=m.threshold{m.grow();i=m.bucket(h)}
        return m.put(key,h,i,&groupVector[int32]{values:[]int32{next}})
    }
    if !keep{
        // (Some,None): splice using the captured predecessor, no second
        // hash or equality. HashMap does not shrink on this removal.
        if prev!=nil{prev.next=found.next}else{m.table[i]=found.next}
        m.size--
        return true
    }
    // (Some,Some): mutate the actual retained node, keep its key.
    found.vector.values[0]=next
    return true
}

// DiffVector implements the actual StrictOptimizedSeqOps.diff selected by
// immutable.Vector. Both inputs are already produced in their source
// encounter order. If either is empty, return the original left without
// hashing/equality, traversal or building. Otherwise first completely
// count right occurrences, then walk left and addOne only in the None
// callback. Source Int arithmetic and HashMap update/remove are retained.
// The VectorBuilder element projection is fresh on nonempty result and
// canonical empty on zero; unlike filterImpl, equal contents do not reuse
// left outside the explicit empty fast branch. No Set membership shortcut.
func DiffVector[A any](left,right []A,ops *Ops[A])([]A,VectorDiffResult,bool){
    if uint64(len(left))>uint64(1<<31-1)||uint64(len(right))>uint64(1<<31-1){
        return nil,VectorDiffReuseLeft,false
    }
    if len(left)==0||len(right)==0{return left,VectorDiffReuseLeft,true}
    if !ops.valid(){return nil,VectorDiffReuseLeft,false}
    occ:=&groupTable[A,int32]{table:make([]*groupNode[A,int32],16),threshold:12,keys:ops}
    for _,y:=range right{
        if !occurrenceUpdateWith(occ,y,func(n int32,found bool)(int32,bool){
            if !found{return 1,true}
            return n+1,true
        }){return nil,VectorDiffReuseLeft,false}
    }
    // Source newSpecificBuilder uses Vector.newBuilder after occCounts.
    // Program.Members uses the ordered element projection. Append inside
    // the actual remapping callback before returning None to updateWith.
    var out []A
    for _,x:=range left{
        if !occurrenceUpdateWith(occ,x,func(n int32,found bool)(int32,bool){
            if !found{out=append(out,x);return 0,false}
            if n==1{return 0,false}
            return n-1,true
        }){return nil,VectorDiffReuseLeft,false}
    }
    if len(out)==0{return nil,VectorDiffCanonicalEmpty,true}
    return out,VectorDiffFresh,true
}
