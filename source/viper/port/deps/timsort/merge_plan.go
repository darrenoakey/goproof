// Dormant source-algorithm prerequisite for the Gobra position sort.
// Behavior reference: OpenJDK jdk-21+35 java.util.TimSort, exact source
// SHA256 f147bfc6470b811546384b17b7fd3ed278586db806f445d66151a34f617c0d19.
// Original TimSort authors include Oracle, Google and Josh Bloch; see
// https://github.com/openjdk/jdk/blob/jdk-21%2B35/src/java.base/share/classes/java/util/TimSort.java
// (GPLv2 with Classpath exception). This Go implementation expresses the
// search thresholds and run scheduling independently; no Java source text
// or runtime is included. No large-sort consumer or merge body yet.
package timsort

type scopedPositionMergeUnavailable struct{}
func (*scopedPositionMergeUnavailable) Error() string {
    return "unresolved pinned position merge operation"
}

const scopedPositionMaxInt = int64(1<<31-1)

func scopedPositionSourceLength(n int) bool {
    return n>=0 && int64(n)<=scopedPositionMaxInt
}

// Java's signed Int doubling saturates at the local maximum on overflow;
// a subsequent bound clamp also handles ordinary overshoot.
func scopedPositionNextProbe(probe,limit int) int {
    next:=int64(probe)*2+1
    if next>scopedPositionMaxInt || next>int64(limit) { return limit }
    return int(next)
}

// The two source gallops use the same ordering-probe sequence with
// differing treatment of equality: lower bound counts values < key,
// upper bound counts values <= key. The comparator always receives
// (key, value at probe), including the initial hint and binary search.
func scopedPositionGallop[T any](key T,values []T,base,length,hint int,compare func(T,T)int,upper bool) int {
    if compare==nil || !scopedPositionSourceLength(len(values)) || base<0 || base>len(values) ||
        length<=0 || length>len(values)-base || hint<0 || hint>=length { panic(&scopedPositionMergeUnavailable{}) }
    passes:=func(offset int) bool {
        sign:=compare(key,values[base+offset])
        return sign>0 || upper&&sign==0
    }
    last,probe:=0,1
    var low,high int
    if passes(hint) {
        reach:=length-hint
        for probe<reach && passes(hint+probe) {
            last=probe
            probe=scopedPositionNextProbe(probe,reach)
        }
        if probe>reach { probe=reach }
        low,high=hint+last+1,hint+probe
    } else {
        reach:=hint+1
        for probe<reach && !passes(hint-probe) {
            last=probe
            probe=scopedPositionNextProbe(probe,reach)
        }
        if probe>reach { probe=reach }
        low,high=hint-probe+1,hint-last
    }
    for low<high {
        mid:=low+(high-low)/2
        if passes(mid) { low=mid+1 } else { high=mid }
    }
    return low
}

func scopedPositionMinRun(length int) int {
    if !scopedPositionSourceLength(length) { panic(&scopedPositionMergeUnavailable{}) }
    // Retain whether any discarded low bit was set.
    rounded:=0
    for length>=32 {
        rounded|=length&1
        length/=2
    }
    return length+rounded
}

type scopedPositionRun struct { base,length int }

type scopedPositionRunStack struct {
    entries []scopedPositionRun
    total,limit int
}

func newScopedPositionRunStack(total int) *scopedPositionRunStack {
    if total<32 || !scopedPositionSourceLength(total) { panic(&scopedPositionMergeUnavailable{}) }
    limit:=49
    switch {
    case total<120: limit=5
    case total<1542: limit=10
    case total<119151: limit=24
    }
    return &scopedPositionRunStack{entries:make([]scopedPositionRun,0,limit),total:total,limit:limit}
}

func (s *scopedPositionRunStack) push(run scopedPositionRun) {
    if s==nil||len(s.entries)>=s.limit||run.base<0||run.base>s.total||
        run.length<=0||run.length>s.total-run.base { panic(&scopedPositionMergeUnavailable{}) }
    expected:=0
    if n:=len(s.entries); n!=0 { p:=s.entries[n-1]; expected=p.base+p.length }
    if run.base!=expected { panic(&scopedPositionMergeUnavailable{}) }
    s.entries=append(s.entries,run)
}

// Check the two possible three-run inequalities before deciding whether
// the top run pair is already ordered by length. The smaller outside
// run selects the adjacent pair; ties use the top pair.
func (s *scopedPositionRunStack) collapseIndex(force bool) (int,bool) {
    n:=len(s.entries)-2
    if n<0 { return 0,false }
    length:=func(i int) int64 { return int64(s.entries[i].length) }
    if force {
        if n>0 && length(n-1)<length(n+1) { n-- }
        return n,true
    }
    violatesBefore:=n>0 && length(n-1)<=length(n)+length(n+1)
    violatesEarlier:=n>1 && length(n-2)<=length(n)+length(n-1)
    if violatesBefore || violatesEarlier {
        if length(n-1)<length(n+1) { n-- }
        return n,true
    }
    if length(n)>length(n+1) { return 0,false }
    return n,true
}

// Record the combined length and remove the neighboring entry before
// any compare during the trim, as the source mergeAt does.
func (s *scopedPositionRunStack) combine(index int) (scopedPositionRun,scopedPositionRun) {
    n:=len(s.entries)
    if n<2||index<0||(index!=n-2&&index!=n-3) { panic(&scopedPositionMergeUnavailable{}) }
    left,right:=s.entries[index],s.entries[index+1]
    if left.length<=0||right.length<=0||left.base+left.length!=right.base { panic(&scopedPositionMergeUnavailable{}) }
    s.entries[index].length=left.length+right.length
    if index==n-3 { s.entries[index+1]=s.entries[index+2] }
    s.entries=s.entries[:n-1]
    return left,right
}

type scopedPositionMergeSpan struct {
    left,right scopedPositionRun
    // A forward merge copies the shorter left run; otherwise the
    // backward merge copies the shorter right run.
    forward bool
}

func scopedPositionTrimMerge[T any](values []T,left,right scopedPositionRun,compare func(T,T)int) (scopedPositionMergeSpan,bool) {
    if left.base<0||left.length<=0||right.length<=0||left.base>len(values)||
        left.length>len(values)-left.base||left.base+left.length!=right.base||
        right.length>len(values)-right.base { panic(&scopedPositionMergeUnavailable{}) }
    // Exclude the left prefix <= first right item (stable tie), using the
    // first left item as the hint. A consumed left run requires no
    // subsequent probe or merge callback.
    skip:=scopedPositionGallop(values[right.base],values,left.base,left.length,0,compare,true)
    left.base+=skip
    left.length-=skip
    if left.length==0 { return scopedPositionMergeSpan{},false }
    // Retain only the right prefix strictly less than the last remaining
    // left item, with the source's final right element as hint.
    right.length=scopedPositionGallop(values[left.base+left.length-1],values,right.base,right.length,right.length-1,compare,false)
    if right.length==0 { return scopedPositionMergeSpan{},false }
    return scopedPositionMergeSpan{left:left,right:right,forward:left.length<=right.length},true
}

// The source performs each selected trim and real merge synchronously,
// before looking at the updated stack again. Only an actual separately
// completed forward/backward merge implementation may supply merge.
// There is deliberately no default or large-sort caller in this donor.
func scopedPositionCollapse[T any](s *scopedPositionRunStack,values []T,compare func(T,T)int,force bool,merge func(scopedPositionMergeSpan)) {
    if s==nil||len(values)!=s.total||compare==nil||merge==nil { panic(&scopedPositionMergeUnavailable{}) }
    for {
        index,ok:=s.collapseIndex(force)
        if !ok { return }
        left,right:=s.combine(index)
        span,needed:=scopedPositionTrimMerge(values,left,right,compare)
        if needed { merge(span) }
    }
}
