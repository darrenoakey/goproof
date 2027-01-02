// Shared default JDK21 comparator-sort implementation, relocated from
// the reviewed Gobra scoped_global_position_small_sort.go source.
// All algorithm methods below are preserved unchanged.
package timsort

// SourceLength is the JVM array length bound used by retained source callers.
func SourceLength(n int) bool { return scopedPositionSourceLength(n) }

// Sort applies the reviewed default comparator path to the supplied slice.
func Sort[T any](values []T, compare func(T,T)int) {
    scopedPositionTimSort(values,compare)
}

// The source treats a strictly descending initial run separately from an
// ascending/nondecreasing one, and reverses only the former.
func scopedPositionNaturalRun[T any](a []T,lo,hi int,compare func(T,T)int) int {
    next:=lo+1
    if next==hi { return 1 }
    descending:=compare(a[next],a[lo])<0
    next++
    if descending {
        for next<hi && compare(a[next],a[next-1])<0 { next++ }
        for left,right:=lo,next-1; left<right; left,right=left+1,right-1 {
            a[left],a[right]=a[right],a[left]
        }
    } else {
        for next<hi && compare(a[next],a[next-1])>=0 { next++ }
    }
    return next-lo
}

// Binary insertion extends an existing sorted range. Equal pivot keys
// take the upper insertion boundary, preserving original representatives.
func scopedPositionBinaryInsertion[T any](a []T,lo,hi,start int,compare func(T,T)int) {
    if start==lo { start++ }
    for i:=start;i<hi;i++ {
        pivot:=a[i]
        left,right:=lo,i
        for left<right {
            mid:=left+(right-left)/2
            if compare(pivot,a[mid])<0 { right=mid } else { left=mid+1 }
        }
        copy(a[left+1:i+1],a[left:i])
        a[left]=pivot
    }
}

// Default (non-legacy) OpenJDK21 comparator path. Do not replace source
// comparison order with a native sort. All merges use one per-sort
// workspace and adaptive threshold, allocated before the first run.
func scopedPositionTimSort[T any](a []T,compare func(T,T)int) {
    n:=len(a)
    if n<2 { return }
    if !scopedPositionSourceLength(n)||compare==nil { panic(&scopedPositionMergeUnavailable{}) }
    if n<32 {
        run:=scopedPositionNaturalRun(a,0,n,compare)
        scopedPositionBinaryInsertion(a,0,n,run,compare)
        return
    }

    state:=newScopedPositionMergeState(a,compare)
    stack:=newScopedPositionRunStack(n)
    minRun:=scopedPositionMinRun(n)
    merge:=func(span scopedPositionMergeSpan) {
        if span.forward { state.mergeLo(span) } else { state.mergeHi(span) }
    }
    low,remaining:=0,n
    for remaining>0 {
        length:=scopedPositionNaturalRun(a,low,n,compare)
        if length<minRun {
            forced:=minRun
            if remaining<=minRun { forced=remaining }
            scopedPositionBinaryInsertion(a,low,low+forced,low+length,compare)
            length=forced
        }
        stack.push(scopedPositionRun{base:low,length:length})
        scopedPositionCollapse(stack,a,compare,false,merge)
        low+=length
        remaining-=length
    }
    scopedPositionCollapse(stack,a,compare,true,merge)
    if low!=n||len(stack.entries)!=1||stack.entries[0].base!=0||stack.entries[0].length!=n { panic(&scopedPositionMergeUnavailable{}) }
}
