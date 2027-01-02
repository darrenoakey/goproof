// Selected actual Scala 2.13.18 ArrayBuffer strict flatMap with
// Set callback and original immutable Set.from(ArrayBuffer).
// Copyright EPFL and Lightbend; Apache 2.0.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceResolverBufferFlatMapSet[A,B any](src *sourceResolverBuffer[A],f func(A)(scalachamp.Set[B],bool))(*sourceResolverBuffer[B],bool){
    if !src.known()||f==nil{return nil,false}
    // Original selected fresh ArrayBuffer.newBuilder before source
    // checked iterator. Each callback returns actual Set, so addAll
    // takes inherited Growable.addAll actual Set iterator path.
    out:=sourceResolverEmptyBuffer[B]()
    if !src.foreach(func(a A)bool{
        s,k:=f(a);if !k||!s.Valid(){return false}
        it,k:=scalachamp.NewSourceSetIterator(s);if !k{return false}
        for{more,k:=it.HasNext();if !k{return false};if !more{return true};v,k:=it.Next();if !k||!out.addOne(v){return false}}
    }){return nil,false}
    return out,true
}
func sourceResolverBufferToSet[A any](src *sourceResolverBuffer[A],ops *scalachamp.Ops[A])(scalachamp.Set[A],bool){
    var no scalachamp.Set[A]
    if !src.known(){return no,false}
    // Original Set.from knownSize0 early, positive builder before
    // actual ArrayBuffer checked iterator, no native slice Set.
    if src.size==0{return scalachamp.Empty(ops,scalachamp.SetFactory)}
    b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!src.foreach(b.Add){return no,false}
    return b.Result(),true
}
