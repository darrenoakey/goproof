// Scala 2.13.18 immutable.List.flatMap selected actual Set inner
// iterator. Copyright EPFL and Lightbend; Apache 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
func FlatMapSetIteratorQualified[A,B any](v List[A],f func(A)(scalachamp.Set[B],bool))(List[B],bool){
    if !v.Known()||f==nil{return List[B]{},false}
    var out listBuilder[B]
    for rest:=v;!rest.IsEmpty();rest=rest.DropOne(){
        inner,k:=f(rest.Head());if !k||!inner.Valid(){return List[B]{},false}
        it,k:=scalachamp.NewSourceSetIterator(inner);if !k{return List[B]{},false}
        for{more,k:=it.HasNext();if !k{return List[B]{},false};if !more{break};v,k:=it.Next();if !k{return List[B]{},false};out.add(v)}
    }
    return out.finish(),true
}
