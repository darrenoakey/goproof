// Scala 2.13.18 StrictOptimizedIterableOps.zipWithIndex actual source
// List builder/iterator path; EPFL/Lightbend Apache 2.0.
package sourcewriterlist
type SourceIndexedPair[A any]struct{Value A;Index int32}
func ZipWithIndexQualified[A any](v List[A])(List[*SourceIndexedPair[A]],bool){
    if !v.Known(){return List[*SourceIndexedPair[A]]{},false}
    // Original fresh builder before actual iterator.
    var b listBuilder[*SourceIndexedPair[A]];var n int32
    it,k:=NewSourceListIterator(v);if !k{return List[*SourceIndexedPair[A]]{},false}
    for{
        more,k:=it.HasNext();if !k{return List[*SourceIndexedPair[A]]{},false};if !more{break}
        x,k:=it.Next();if !k{return List[*SourceIndexedPair[A]]{},false}
        b.add(&SourceIndexedPair[A]{x,n});n++
    }
    return b.finish(),true
}
