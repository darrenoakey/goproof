// Dormant Go expression of the default JDK21 comparator-sort behavior,
// using the already-reviewed run trimming/gallop producer.
// Reference: OpenJDK jdk-21+35 java.util.TimSort (Oracle, Google, Josh
// Bloch; GPLv2 with Classpath exception), exact source SHA256
// f147bfc6470b811546384b17b7fd3ed278586db806f445d66151a34f617c0d19.
// https://github.com/openjdk/jdk/blob/jdk-21%2B35/src/java.base/share/classes/java/util/TimSort.java
// No Java source text, runtime or active large-sort caller is included.
package timsort

import "gobra-direct/viper/rt"

// Shared state for one source sort. Arrays.sort passes no workspace, so
// our temporary array's base is always zero. Keep the same references
// and adaptive threshold across every forward and backward merge.
type scopedPositionMergeState[T any] struct {
    values []T
    compare func(T,T)int
    minGallop int
    temp []T
}

func newScopedPositionMergeState[T any](values []T,compare func(T,T)int) *scopedPositionMergeState[T] {
    if len(values)<32||!scopedPositionSourceLength(len(values))||compare==nil { panic(&scopedPositionMergeUnavailable{}) }
    size:=len(values)/2
    if size>256 { size=256 }
    return &scopedPositionMergeState[T]{values:values,compare:compare,minGallop:7,temp:make([]T,size)}
}

// Source ensureCapacity replaces the workspace only on growth. It uses
// the next strictly larger power of two unless signed Int overflows,
// and limits normal growth to half the array length.
func (s *scopedPositionMergeState[T]) ensureTemp(needed int) []T {
    if s==nil||needed<=0||needed>len(s.values)/2 { panic(&scopedPositionMergeUnavailable{}) }
    if len(s.temp)<needed {
        size:=int64(1)
        for size<=int64(needed) { size*=2 }
        if size>scopedPositionMaxInt { size=int64(needed) } else if size>int64(len(s.values)/2) { size=int64(len(s.values)/2) }
        s.temp=make([]T,int(size))
    }
    return s.temp
}

func (s *scopedPositionMergeState[T]) checkMergeSpan(span scopedPositionMergeSpan,forward bool) {
    if s==nil||s.compare==nil||s.minGallop<1||span.forward!=forward { panic(&scopedPositionMergeUnavailable{}) }
    a,b:=span.left,span.right
    if a.base<0||a.length<=0||b.length<=0||a.base>len(s.values)||
        a.length>len(s.values)-a.base||b.base!=a.base+a.length||
        b.length>len(s.values)-b.base || (a.length<=b.length)!=forward { panic(&scopedPositionMergeUnavailable{}) }
}

// Forward merge copies the shorter left run into reusable temporary
// storage and fills the destination from its low end. A tie retains
// the left representative first. No speculative comparisons.
func (s *scopedPositionMergeState[T]) mergeLo(span scopedPositionMergeSpan) {
    s.checkMergeSpan(span,true)
    values:=s.values
    left,right:=span.left.length,span.right.length
    temp:=s.ensureTemp(left)
    copy(temp[:left],values[span.left.base:span.left.base+left])
    l,r,out:=0,span.right.base,span.left.base

    takeLeft:=func() {
        values[out]=temp[l]
        out++; l++; left--
    }
    takeRight:=func() {
        values[out]=values[r]
        out++; r++; right--
    }
    finishSingleLeft:=func() {
        copy(values[out:out+right],values[r:r+right])
        values[out+right]=temp[l]
    }

    // Trim guarantees the first right element precedes the first left.
    // These degenerate branches do not write the adaptive threshold.
    takeRight()
    if right==0 {
        copy(values[out:out+left],temp[l:l+left])
        return
    }
    if left==1 {
        finishSingleLeft()
        return
    }

    threshold:=s.minGallop
merge:
    for {
        leftWins,rightWins:=0,0
        // Ordinary mode always executes one comparison before testing
        // its consecutive-win threshold. Comparator order is right,left.
        for {
            if s.compare(values[r],temp[l])<0 {
                takeRight()
                leftWins=0
                rightWins++
                if right==0 { break merge }
            } else {
                takeLeft()
                leftWins++
                rightWins=0
                if left==1 { break merge }
            }
            if (leftWins|rightWins)>=threshold { break }
        }

        // Gallop mode: upper-bound left block, one right item, lower-
        // bound right block, one left item. Each exhaustion test occurs
        // before the next comparison or threshold change.
        for {
            leftWins=scopedPositionGallop(values[r],temp,l,left,0,s.compare,true)
            if leftWins!=0 {
                copy(values[out:out+leftWins],temp[l:l+leftWins])
                out+=leftWins; l+=leftWins; left-=leftWins
                if left<=1 { break merge }
            }
            takeRight()
            if right==0 { break merge }

            rightWins=scopedPositionGallop(temp[l],values,r,right,0,s.compare,false)
            if rightWins!=0 {
                copy(values[out:out+rightWins],values[r:r+rightWins])
                out+=rightWins; r+=rightWins; right-=rightWins
                if right==0 { break merge }
            }
            takeLeft()
            if left==1 { break merge }

            threshold--
            if leftWins<7&&rightWins<7 { break }
        }
        // Source penalizes leaving gallop mode after a completed round.
        if threshold<0 { threshold=0 }
        threshold+=2
    }

    // A comparator failure escapes before this update; normal loop exit
    // writes the threshold before any final copy or contract failure.
    if threshold<1 { threshold=1 }
    s.minGallop=threshold
    switch {
    case left==1:
        finishSingleLeft()
    case left==0:
        panic(rt.NewIllegalArgumentException("Comparison method violates its general contract!"))
    default:
        copy(values[out:out+left],temp[l:l+left])
    }
}
