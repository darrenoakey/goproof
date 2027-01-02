// Source: Scala 2.13.18 mutable.Buffer / ArrayBuffer / IndexedSeq.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package silver
import "gobra-direct/viper/deps/sourcewriterlist"

// Actual selected mutable.Buffer.empty delegates to ArrayBuffer.empty,
// fresh storage and default initial capacity, retained source occurrence.
// No external mutable storage projections or physical JVM backing claim.
type sourceResolverBuffer[A any] struct{
    self *sourceResolverBuffer[A]
    data []A
    size int
    mutation int32
}
func sourceResolverEmptyBuffer[A any]()*sourceResolverBuffer[A]{
    b:=&sourceResolverBuffer[A]{data:make([]A,16)}
    b.self=b;return b
}
func(b *sourceResolverBuffer[A])known()bool{return b!=nil&&b.self==b&&b.size>=0&&b.size<=len(b.data)}
func(b *sourceResolverBuffer[A])ensureSize(n int)bool{
    if n<=len(b.data){return true}
    // Exact normal doubling/target/DefaultInitialSize branch;
    // exceptional maximum JVM array limit remains technical.
    if n<0||n>1<<29||len(b.data)>1<<28{return false}
    size:=len(b.data)*2
    if size<16{size=16}
    if size<n{size=n}
    next:=make([]A,size);copy(next,b.data[:b.size]);b.data=next
    return true
}
func(b *sourceResolverBuffer[A])addOne(v A)bool{
    if !b.known(){return false}
    b.mutation++
    n:=b.size+1
    if len(b.data)<=n-1&&!b.ensureSize(n){return false}
    b.size=n;b.data[n-1]=v
    return true
}
func(b *sourceResolverBuffer[A])addAll(other *sourceResolverBuffer[A])bool{
    if !b.known()||!other.known(){return false}
    n:=other.size
    if n>0{
        b.mutation++
        if !b.ensureSize(b.size+n){return false}
        copy(b.data[b.size:b.size+n],other.data[:n])
        b.size+=n
    }
    return true
}
func(b *sourceResolverBuffer[A])clear()bool{
    if !b.known(){return false}
    b.mutation++
    clear(b.data[:b.size]);b.size=0
    return true
}
// Original view iterator captures size, then expected mutationCount;
// CheckedIterator.hasNext guards each loop before next's private
// remaining test. Even final hasNext checks mutation after callback.
func(b *sourceResolverBuffer[A])foreach(f func(A)bool)bool{
    if !b.known()||f==nil{return false}
    n:=b.size;expected:=b.mutation
    for i:=0;;i++{
        if b.mutation!=expected{return false}
        if i>=n{return true}
        value:=b.data[i] // actual next advances before callback
        if !f(value){return false}
    }
}
func(b *sourceResolverBuffer[A])filter(f func(A)(bool,bool))(*sourceResolverBuffer[A],bool){
    if !b.known()||f==nil{return nil,false}
    // Original StrictOptimizedIterableOps.filterImpl builder before
    // iterator; fresh ArrayBuffer even when all/none pass.
    out:=sourceResolverEmptyBuffer[A]()
    if !b.foreach(func(v A)bool{
        keep,known:=f(v);if !known{return false}
        if keep{return out.addOne(v)}
        return true
    }){return nil,false}
    return out,true
}
func(b *sourceResolverBuffer[A])toSeq()(sourcewriterlist.List[A],bool){
    if !b.known(){return sourcewriterlist.List[A]{},false}
    // Actual immutable.Seq.from delegates List.from. No external
    // callbacks; canonical Nil for knownSize0, new positive List.
    return sourcewriterlist.Literal(b.data[:b.size]...),true
}
