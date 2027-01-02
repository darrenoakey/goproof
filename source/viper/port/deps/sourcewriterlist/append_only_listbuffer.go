// Scala 2.13.18 ListBuffer addOne/result and StrictOptimizedSeqOps
// distinctBy selected source path. Copyright EPFL and Lightbend; Apache 2.0.
package sourcewriterlist
// Private append-only ListBuffer owner. No mutation after result is
// published and no native slice or fallback. Physical releaseFence held.
type sourceAppendOnlyListBuffer[A any]struct{listBuilder[A];length,mutation int32;aliased,sealed bool}
func(b *sourceAppendOnlyListBuffer[A])addOne(v A)bool{
    if b==nil||b.sealed||b.aliased||b.length==2147483647{return false}
    b.mutation++
    b.add(v);b.length++;return true
}
func(b *sourceAppendOnlyListBuffer[A])result()List[A]{
    b.aliased=b.length!=0;b.sealed=true;return b.finish()
}
func BuildAppendOnlyListBuffer[A any](visit func(func(A)bool)bool)(List[A],bool){
    if visit==nil{return List[A]{},false}
    b:=&sourceAppendOnlyListBuffer[A]{}
    if !visit(b.addOne){b.sealed=true;return List[A]{},false}
    return b.result(),true
}
func DistinctIteratorQualified[A any](v List[A],newSeen func()(func(A)(bool,bool),bool))(List[A],bool){
    if !v.Known()||newSeen==nil{return List[A]{},false}
    b:=&sourceAppendOnlyListBuffer[A]{}
    add,k:=newSeen();if !k||add==nil{return List[A]{},false}
    it,k:=NewSourceListIterator(v);if !k{return List[A]{},false}
    for{
        more,k:=it.HasNext();if !k{return List[A]{},false};if !more{break}
        x,k:=it.Next();if !k{return List[A]{},false}
        included,k:=add(x);if !k||included&&!b.addOne(x){return List[A]{},false}
    }
    return b.result(),true
}
