// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual Scala StrictOptimizedIterableOps.flatMap selected fitting
// VectorBuilder.addAll actual List or Vector receiver families.
package silver
import("gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourcewriterlist")
func sourceFittingVectorFlatMap[A,B any](receiver sourcewritervec.SourceWriterEffectVector[A],f func(A)(SourceDomainSeq[B],bool))(sourcewritervec.SourceWriterEffectVector[B],bool){
    var no sourcewritervec.SourceWriterEffectVector[B]
    if f==nil{return no,false}
    b,k:=sourcewritervec.NewSourceFittingVectorBuilder[A,B](receiver);if !k{return no,false}
    if receiver.Len()==0{return b.Result()}
    it,k:=sourcewritervec.NewSourceFittingVectorIterator(receiver);if !k{return no,false}
    for{
        more,k:=it.HasNext();if !k{return no,false};if !more{break}
        a,k:=it.Next();if !k{return no,false};inner,k:=f(a);if !k||!inner.known(){return no,false}
        if inner.vector.Known(){if !b.AddVector(inner.vector){return no,false}}else{
            // Original non-Vector addAll -> Growable.addAll actual
            // List iterator with each addOne before next demand.
            iter,k:=sourcewriterlist.NewSourceListIterator(inner.list);if !k{return no,false}
            for{more,k:=iter.HasNext();if !k{return no,false};if !more{break};v,k:=iter.Next();if !k||!b.AddOne(v){return no,false}}
        }
    }
    return b.Result()
}
