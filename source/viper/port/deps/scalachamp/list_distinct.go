// Source: Scala 2.13.18 List.scala79–85, Seq.scala206,
// StrictOptimizedSeqOps.scala24–33 and mutable.HashSet.scala38–91,
// 153–173,251–294,415–428. Copyright EPFL and Lightbend, Inc. dba Akka;
// Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
// Actual strict List.distinct identity-key traversal, projected result.
package scalachamp

// SourceStrictListDistinct projects the original List result in order,
// including first representative retention. Only source List iteration
// and its strict builder path are represented; no slice/List identity
// equivalence. Exact mutable.HashSet.add, not immutable Set.incl or a
// native map. Same signed sorted bucket and split implementation as
// reviewed mutable HashMap; payload is unused, never exposed or replaced.
func SourceStrictListDistinct[A any](values []A,ops *Ops[A])([]A,bool){
    return sourceStrictSeqDistinctValues(values,ops)
}

// Actual Vector mixes StrictOptimizedSeqOps (Vector.scala120).
// Its distinctBy uses that same ordered mutable.HashSet.add loop and
// its own builder. Return only the ordered result values, not a
// fabricated List/Vector identity, from an actual admitted Vector site.
func SourceStrictVectorDistinct[A any](values []A,ops *Ops[A])([]A,bool){
    return sourceStrictSeqDistinctValues(values,ops)
}

func sourceStrictSeqDistinctValues[A any](values []A,ops *Ops[A])([]A,bool){
    return SourceStrictVectorDistinctBy(values,func(a A)A{return a},ops)
}

// Actual StrictOptimizedSeqOps.distinctBy(f): f(next) is evaluated once
// BEFORE calling mutable.HashSet.add, which itself grows before hashing.
// Return the retained first value, not its key or a regrouped entry.
// Actual mutable.HashSet used only by StrictOptimizedSeqOps.distinctBy.
// Private table retained across source List/Vector builder callbacks.
type SourceDistinctSet[K any]struct{self *SourceDistinctSet[K];seen *groupTable[K,struct{}]}
func NewSourceDistinctSet[K any](ops *Ops[K])(*SourceDistinctSet[K],bool){
    if !ops.valid(){return nil,false}
    x:=&SourceDistinctSet[K]{seen:&groupTable[K,struct{}]{table:make([]*groupNode[K,struct{}],16),threshold:12,keys:ops}}
    x.self=x;return x,true
}
func(x *SourceDistinctSet[K])Add(key K)(bool,bool){
    if x==nil||x.self!=x||x.seen==nil{return false,false}
    seen:=x.seen
    // Original add grows before computeHash, even duplicate.
    if seen.size+1>=seen.threshold{
        if len(seen.table)>=1<<30{return false,false}
        seen.grow()
    }
    raw,known:=seen.keys.hash(key)
    if !known{return false,false}
    h:=mutableImprove(raw)
    i:=seen.bucket(h)
    var prev *groupNode[K,struct{}]
    n:=seen.table[i]
    for n!=nil&&n.hash<=h{
        if n.hash==h{
            equal,known:=seen.keys.equal(key,n.key)
            if !known{return false,false}
            if equal{return false,true}
        }
        prev,n=n,n.next
    }
    entry:=&groupNode[K,struct{}]{key:key,hash:h,next:n}
    if prev==nil{seen.table[i]=entry}else{prev.next=entry}
    seen.size++
    return true,true
}
func SourceStrictVectorDistinctBy[A,K any](values []A,keyOf func(A)K,ops *Ops[K])([]A,bool){
    seen,known:=NewSourceDistinctSet(ops);if !known{return nil,false}
    var out []A
    for _,next:=range values{
        key:=keyOf(next)
        included,known:=seen.Add(key);if !known{return nil,false}
        if included{out=append(out,next)}
    }
    return out,true
}

// Actual mutable.HashSet.clear retains table allocation and threshold.
func(x *SourceDistinctSet[K])Clear()bool{
    if x==nil||x.self!=x||x.seen==nil{return false}
    clear(x.seen.table);x.seen.size=0
    return true
}

// Actual mutable.HashSet(singleton) from a strict knownSize=1
// varargs receiver: cap=int((1+1)/.75)=2, tableSizeFor(2)=8,
// threshold=6. addAll sizeHint is still 8, before the one add.
func NewSourceSingletonMutableSet[K any](key K,ops *Ops[K])(*SourceDistinctSet[K],bool){
    if !ops.valid(){return nil,false}
    x:=&SourceDistinctSet[K]{seen:&groupTable[K,struct{}]{table:make([]*groupNode[K,struct{}],8),threshold:6,keys:ops}}
    x.self=x
    added,known:=x.Add(key);if !known||!added{return nil,false}
    return x,true
}
