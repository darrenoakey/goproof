// Scala 2.13.18 List.scala278–295, LinearSeq.iterator and
// Vector.scala130–132/2239–2269. EPFL/Lightbend Apache 2.0.
// Actual List.flatMap selected retained List or fitting Vector products.
package sourcewriterlist
import "gobra-direct/viper/deps/sourcewritervec"
func FlatMapSeqIteratorQualified[A,B any](v List[A],f func(A)(List[B],sourcewritervec.SourceWriterEffectVector[B],bool))(List[B],bool){
    if !v.Known()||f==nil{return List[B]{},false}
    // Original outer List direct rest/head, separate actual inner
    // iterator. Full each inner append-only cons chain before rest.tail.
    var out listBuilder[B]
    for rest:=v;!rest.IsEmpty();rest=rest.DropOne(){
        list,vec,k:=f(rest.Head());if !k||list.Known()==vec.Known(){return List[B]{},false}
        if list.Known(){
            it,k:=NewSourceListIterator(list);if !k{return List[B]{},false}
            for{more,k:=it.HasNext();if !k{return List[B]{},false};if !more{break};value,k:=it.Next();if !k{return List[B]{},false};out.add(value)}
        }else{
            if vec.Len()==0{continue} // actual Vector.emptyIterator
            it,k:=sourcewritervec.NewSourceFittingVectorIterator(vec);if !k{return List[B]{},false}
            for{more,k:=it.HasNext();if !k{return List[B]{},false};if !more{break};value,k:=it.Next();if !k{return List[B]{},false};out.add(value)}
        }
    }
    return out.finish(),true
}
