// Scala 2.13.18 immutable.List.flatMap and LinearSeq.iterator selected
// retained concrete List callback results. EPFL/Lightbend Apache 2.0.
package sourcewriterlist

type sourceFlatMapListCell[A any] struct{source List[A];tail,resolved bool;value List[A]}
func(c *sourceFlatMapListCell[A])get()List[A]{
    if !c.resolved{c.value=c.source;if c.tail{c.value=c.source.DropOne()};c.resolved=true}
    return c.value
}
type sourceFlatMapListIterator[A any] struct{these *sourceFlatMapListCell[A]}
func(i *sourceFlatMapListIterator[A])hasNext()bool{return !i.these.get().IsEmpty()}
func(i *sourceFlatMapListIterator[A])next()(A,bool){
    var zero A
    // Original LinearSeqIterator.next independently isEmpty -> hasNext,
    // current lazy cell, head, then a fresh by-name tail cell.
    if !i.hasNext(){return zero,false}
    cur:=i.these.get();v:=cur.Head()
    i.these=&sourceFlatMapListCell[A]{source:cur,tail:true}
    return v,true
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
        i:=&sourceFlatMapListIterator[B]{these:&sourceFlatMapListCell[B]{source:value}}
        for i.hasNext(){e,k:=i.next();if !k{return List[B]{},false};out.add(e)}
    }
    return out.finish(),true
}
