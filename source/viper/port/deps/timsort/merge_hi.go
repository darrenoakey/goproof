// Dormant source-algorithm prerequisite for Gobra's position sort.
// Behavior reference: OpenJDK jdk-21+35 java.util.TimSort, SHA256
// f147bfc6470b811546384b17b7fd3ed278586db806f445d66151a34f617c0d19.
// Original TimSort authors include Oracle, Google and Josh Bloch; see
// https://github.com/openjdk/jdk/blob/jdk-21%2B35/src/java.base/share/classes/java/util/TimSort.java
// (GPLv2 with Classpath exception). Independently expressed in Go using
// half-open runs and overlapping copies, not Java source or runtime.
// Forward merge and shared state/capacity are separate prerequisites.
package timsort

import "gobra-direct/viper/rt"

func (s *scopedPositionMergeState[T]) mergeHi(span scopedPositionMergeSpan) {
    s.checkMergeSpan(span,false)
    values:=s.values
    temp:=s.ensureTemp(span.right.length)
    copy(temp[:span.right.length],values[span.right.base:span.right.base+span.right.length])

    // Keep exclusive ends of the unconsumed left and temporary right
    // runs. The destination ends immediately after the unfilled prefix.
    // Each pull moves the selected suffix, safely overlapping the left.
    leftBase:=span.left.base
    leftEnd:=span.right.base
    rightEnd:=span.right.length
    writeEnd:=span.right.base+span.right.length
    leftRemaining:=func() int{return leftEnd-leftBase}
    pullLeft:=func(n int){
        begin:=leftEnd-n
        writeEnd-=n
        copy(values[writeEnd:writeEnd+n],values[begin:leftEnd])
        leftEnd=begin
    }
    pullRight:=func(n int){
        begin:=rightEnd-n
        writeEnd-=n
        copy(values[writeEnd:writeEnd+n],temp[begin:rightEnd])
        rightEnd=begin
    }

    // The already-trimmed first run has the largest final element.
    // Its first transfer and the two boundary cases precede minGallop
    // access; those early returns do not change the adaptive state.
    pullLeft(1)
    if leftRemaining()==0{
        pullRight(rightEnd)
        return
    }
    if rightEnd==1{
        pullLeft(leftRemaining())
        pullRight(1)
        return
    }

    threshold:=s.minGallop
merge:
    for {
        leftStreak,rightStreak:=0,0
        // Taking from the right for equal elements preserves the left
        // occurrence's earlier position when writing backwards.
        for {
            if s.compare(temp[rightEnd-1],values[leftEnd-1])<0{
                pullLeft(1)
                leftStreak++
                rightStreak=0
                if leftRemaining()==0{break merge}
            }else{
                pullRight(1)
                rightStreak++
                leftStreak=0
                if rightEnd==1{break merge}
            }
            if (leftStreak|rightStreak)>=threshold{break}
        }

        // Alternate suffix search and a single opposite-run transfer.
        // The upper bound selects strictly larger left values; the lower
        // bound selects greater-or-equal right values. Neither reverses
        // the comparator's source (key, probe) argument direction.
        for {
            leftCount:=leftRemaining()-scopedPositionGallop(temp[rightEnd-1],values,leftBase,leftRemaining(),leftRemaining()-1,s.compare,true)
            if leftCount>0{
                pullLeft(leftCount)
                if leftRemaining()==0{break merge}
            }
            pullRight(1)
            if rightEnd==1{break merge}

            rightCount:=rightEnd-scopedPositionGallop(values[leftEnd-1],temp,0,rightEnd,rightEnd-1,s.compare,false)
            if rightCount>0{
                pullRight(rightCount)
                if rightEnd<=1{break merge}
            }
            pullLeft(1)
            if leftRemaining()==0{break merge}
            threshold--
            if leftCount<7 && rightCount<7{break}
        }
        threshold=max(0,threshold)+2
    }

    // The source writes back adaptation before either completion copies
    // or the comparator-contract exception. A comparator panic earlier
    // propagates without publishing the in-progress local threshold.
    s.minGallop=max(1,threshold)
    switch {
    case rightEnd==1:
        pullLeft(leftRemaining())
        pullRight(1)
    case rightEnd==0:
        panic(rt.NewIllegalArgumentException("Comparison method violates its general contract!"))
    default:
        // Left exhausted: the remaining right prefix is in temporary storage.
        pullRight(rightEnd)
    }
}
