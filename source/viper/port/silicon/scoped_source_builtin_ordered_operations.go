// Original InsertionOrderedSet concrete inherited strict map and
// default iterator foreach/forall, exact retained source VectorMap.
package silicon
func sourceBuiltinOrderedMap[A,B any](src *sourceBuiltinOrderedSet[A],w *sourceBuiltinOrderedWitness[B],f func(A)(B,bool))(*sourceBuiltinOrderedSet[B],bool){
    if !src.known()||!w.known()||f==nil||!w.module(){return nil,false}
    // Original iterableFactory.newBuilder before actual source
    // iterator, complete callback then independent addOne.
    builder,k:=sourceBuiltinOrderedNewBuilder(w);if !k{return nil,false}
    it,k:=src.iterator();if !k{return nil,false}
    for{more,k:=it.hasNext();if !k{return nil,false};if !more{break};a,k:=it.next();if !k{return nil,false};b,k:=f(a);if !k||!builder.add(b){return nil,false}}
    return builder.result()
}
func(s *sourceBuiltinOrderedSet[A])foreach(f func(A)bool)bool{
    if !s.known()||f==nil{return false}
    it,k:=s.iterator();if !k{return false}
    for{more,k:=it.hasNext();if !k{return false};if !more{return true};a,k:=it.next();if !k||!f(a){return false}}
}
func(s *sourceBuiltinOrderedSet[A])forall(f func(A)(bool,bool))(bool,bool){
    if !s.known()||f==nil{return false,false}
    it,k:=s.iterator();if !k{return false,false}
    for{more,k:=it.hasNext();if !k{return false,false};if !more{return true,true};a,k:=it.next();if !k{return false,false};yes,k:=f(a);if !k||!yes{return yes,k}}
}
func sourceBuiltinOrderedConcat[A any](left,right *sourceBuiltinOrderedSet[A])(*sourceBuiltinOrderedSet[A],bool){
    if !left.known()||!right.known(){return nil,false}
    // Original StrictOptimizedSetOps.concat starts with coll then
    // independent actual suffix iterator, preserves duplicate identity.
    result:=left
    it,k:=right.iterator();if !k{return nil,false}
    for{more,k:=it.hasNext();if !k{return nil,false};if !more{return result,true};v,k:=it.next();if !k{return nil,false};result,k=result.incl(v);if !k{return nil,false}}
}
