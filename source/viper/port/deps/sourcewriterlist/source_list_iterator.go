// Scala 2.13.18 immutable.List and LinearSeqIterator source
// selected logical iterator; EPFL/Lightbend Apache 2.0.
package sourcewriterlist
type SourceListIterator[A any] struct{inner *sourceFlatMapListIterator[A]}
func NewSourceListIterator[A any](v List[A])(*SourceListIterator[A],bool){
    if !v.Known(){return nil,false}
    // Actual Nil.iterator canonical Iterator.empty, no fresh owner.
    if v.head==nil{return nil,true}
    return &SourceListIterator[A]{inner:&sourceFlatMapListIterator[A]{these:&sourceFlatMapListCell[A]{source:v}}},true
}
func(i *SourceListIterator[A])HasNext()(bool,bool){
    if i==nil{return false,true};if i.inner==nil{return false,false};return i.inner.hasNext(),true
}
func(i *SourceListIterator[A])Next()(A,bool){
    if i==nil||i.inner==nil{var zero A;return zero,false};return i.inner.next()
}
