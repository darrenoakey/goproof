// Scala 2.13.18 immutable.List.flatMap and StrictOptimizedLinearSeqOps.iterator selected
// retained concrete List callback results. EPFL/Lightbend Apache 2.0.
package sourcewriterlist

// List extends StrictOptimizedLinearSeqOps, whose selected actual
// iterator overrides generic LinearSeqIterator with eager tail advance.
type sourceFlatMapListIterator[A any] struct{current List[A]}
func(i *sourceFlatMapListIterator[A])hasNext()bool{return !i.current.IsEmpty()}
func(i *sourceFlatMapListIterator[A])next()(A,bool){
    var zero A
    // Source next reads current.head, then current.tail, then result.
    // Empty next is outside selected success scope.
    if i.current.head==nil{return zero,false}
    v:=i.current.Head();i.current=i.current.DropOne();return v,true
}
func FlatMapListIteratorQualified[A,B any](v List[A],f func(A)(List[B],bool))(List[B],bool){
    if !v.Known()||f==nil{return List[B]{},false}
    // Original rest plus unpublished h/t null, no generic builder or
    // complete outer map. Each f result obtains a separate iterator.
    var out listBuilder[B]
    for rest:=v;!rest.IsEmpty();rest=rest.DropOne(){
        value,k:=f(rest.Head());if !k||!value.Known(){return List[B]{},false}
        // Nil.iterator is canonical Iterator.empty, its hasNext is false.
        if value.head==nil{continue}
        i:=&sourceFlatMapListIterator[B]{current:value}
        for i.hasNext(){e,k:=i.next();if !k{return List[B]{},false};out.add(e)}
    }
    return out.finish(),true
}
