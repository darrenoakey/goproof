// Scala 2.13.18 IterableOps.init/StrictOptimizedIterableOps.dropRight,
// actual selected List positive receiver. EPFL/Lightbend Apache 2.0.
package sourcewriterlist
type sourceListDropOneIterator[A any]struct{underlying *SourceListIterator[A];dropping int32}
func(i *sourceListDropOneIterator[A])skip()bool{
    for i.dropping>0{
        more,k:=i.underlying.HasNext();if !k{return false}
        if more{if _,k:=i.underlying.Next();!k{return false};i.dropping--}else{i.dropping=0}
    };return true
}
func(i *sourceListDropOneIterator[A])hasNext()(bool,bool){if !i.skip(){return false,false};return i.underlying.HasNext()}
func(i *sourceListDropOneIterator[A])next()(A,bool){if !i.skip(){var zero A;return zero,false};return i.underlying.Next()}
func InitPositive[A any](v List[A])(List[A],bool){
    if !v.Known()||v.IsEmpty(){return List[A]{},false}
    return BuildAppendOnlyListBuffer(func(add func(A)bool)bool{
        // Builder.sizeHint(v,delta=-1): knownSize=-1, no size hint.
        raw,k:=NewSourceListIterator(v);if !k{return false}
        lead:=&sourceListDropOneIterator[A]{underlying:raw,dropping:1}
        it,k:=NewSourceListIterator(v);if !k{return false}
        for{
            more,k:=lead.hasNext();if !k{return false};if !more{return true}
            item,k:=it.Next();if !k||!add(item){return false}
            if _,k:=lead.next();!k{return false}
        }
    })
}
func LastPositive[A any](v List[A])(A,bool){
    var zero A;if !v.Known()||v.IsEmpty(){return zero,false}
    these,scout:=v,v.DropOne()
    for !scout.IsEmpty(){these=scout;scout=scout.DropOne()}
    return these.Head(),true
}
