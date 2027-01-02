// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon.scala247–252/285–296 actual Failure.collect/sortBy.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceSiliconFailurePositionKey struct{line,column int32}
func sourceSiliconFailureSortingCriterion(f *Failure)(*sourceSiliconFailurePositionKey,bool){
 if _,k:=sourceSiliconResultFields(f);!k{return nil,false}
 message:=f.Message();transformed,k:=silver.ScopedSourceSiliconVerifierErrorTransformed(message);if !k{return nil,false}
 line,col,k:=silver.ScopedSourceSiliconFailurePosition(transformed);if !k{return nil,false}
 return &sourceSiliconFailurePositionKey{int32(line),int32(col)},true
}
func sourceSiliconFailurePositionCompare(a,b *sourceSiliconFailurePositionKey)int{
 // Original Ordering.Tuple2 compare first line then only tied column.
 if a.line<b.line{return -1};if a.line>b.line{return 1};if a.column<b.column{return -1};if a.column>b.column{return 1};return 0
}
func sourceSiliconCollectSortedFailures(results sourcewriterlist.List[VerificationResult])(sourcewriterlist.List[*Failure],bool){
 var no sourcewriterlist.List[*Failure]
 failures,k:=sourcewriterlist.CollectQualified(results,func(r VerificationResult)(*Failure,bool,bool){if _,k:=sourceSiliconResultFields(r);!k{return nil,false,false};v,k:=r.(*Failure);return v,k,true});if !k{return no,false}
 // Actual Ordering.by calls criterion independently on left then
 // right for every comparison, each original fresh transformedError
 // and tuple; no cached sort key or Go sort substitute.
 return sourcewriterlist.Sorted(failures,func(a,b *Failure)int{
    l,k:=sourceSiliconFailureSortingCriterion(a);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon left failure sort criterion"})}
    r,k:=sourceSiliconFailureSortingCriterion(b);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon right failure sort criterion"})}
    return sourceSiliconFailurePositionCompare(l,r)
 })
}
