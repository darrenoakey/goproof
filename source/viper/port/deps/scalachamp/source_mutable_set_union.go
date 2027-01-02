// Scala2.13.18 mutable.HashSet SetOps.union generic View.Concat
// and actual HashSet.from source logical table and iterators.
// Copyright EPFL/Lightbend; Apache 2.0.
package scalachamp
import "math/bits"
type sourceMutableSetConcatIterator[K any]struct{
    current *SourceMutableSetIterator[K]
    suffix *SourceDistinctSet[K]
    checked,done bool
}
func(i *sourceMutableSetConcatIterator[K])hasNext()(bool,bool){
    if i.checked{return true,true};if i.done{return false,true}
    if i.current!=nil{more,k:=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}}
    if i.suffix!=nil{
        c,k:=NewSourceMutableSetIterator(i.suffix);if !k{return false,false};i.current=c;i.suffix=nil
        more,k:=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}
    }
    i.current=nil;i.done=true;return false,true
}
func(i *sourceMutableSetConcatIterator[K])next()(K,bool){
    var no K;more,k:=i.hasNext();if !k||!more{return no,false};i.checked=false;return i.current.Next()
}
func sourceMutableSetUnionCapacity(size int)(int,bool){
    // Actual default loadFactor .75 and tableSizeFor(highestOneBit
    // ((capacity-1).max(4))*2). Selected ordinary bounded sizes.
    if size<0||size>1<<28{return 0,false}
    cap:=16;if size>0{cap=int(float64(size+1)/0.75)}
    at:=cap-1;if at<4{at=4}
    width:=1<<bits.Len(uint(at));return width,width>0&&width<=1<<30
}
func SourceMutableSetUnion[K any](left,right *SourceDistinctSet[K])(*SourceDistinctSet[K],bool){
    if !left.Known()||!right.Known()||left.seen.keys!=right.seen.keys{return nil,false}
    // Original generic SetOps.concat creates View.Concat, HashSet.from
    // first knownSize left then right before actual table construction.
    l,r:=left.Len(),right.Len();if l>1<<28||r>1<<28||l+r>1<<28{return nil,false}
    width,k:=sourceMutableSetUnionCapacity(l+r);if !k{return nil,false}
    out:=&SourceDistinctSet[K]{seen:&groupTable[K,struct{}]{table:make([]*groupNode[K,struct{}],width),threshold:int(float64(width)*0.75),keys:left.seen.keys}};out.self=out
    // Actual addAll(View.Concat): independent sizeHint knownSize
    // demand; constructor already sized for identical initial count.
    l,r=left.Len(),right.Len();if l>1<<28||r>1<<28||l+r>1<<28{return nil,false}
    hint:=int(float64(l+r+1)/0.75);if hint-1<4{hint=5}
    target:=1<<bits.Len(uint(hint-1));if target>len(out.seen.table){return nil,false}
    // Not HashSet.addAll(HashSet): View is generic, actual Growable
    // iterator calls addOne/add (rehashes each key, source order).
    first,k:=NewSourceMutableSetIterator(left);if !k{return nil,false}
    i:=&sourceMutableSetConcatIterator[K]{current:first,suffix:right}
    for{more,k:=i.hasNext();if !k{return nil,false};if !more{return out,true};v,k:=i.next();if !k{return nil,false};_,k=out.Add(v);if !k{return nil,false}}
}
