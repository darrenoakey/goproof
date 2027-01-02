// Scala 2.13.18 immutable Set actual map concrete factory,
// StrictOptimizedIterableOps.map. EPFL/Lightbend Apache 2.0.
package scalachamp
func SourceSetMapActual[A,B any](src Set[A],ops *Ops[B],f func(A)(B,bool))(Set[B],bool){
    var no Set[B];if !src.Valid()||!ops.valid()||f==nil{return no,false}
    // Compact EmptySet inherits generic View.Map knownSize==0,
    // Set.from canonical empty without constructing source iterator.
    if !src.hashed&&src.Len()==0{return Empty(ops,SetFactory)}
    // Strict positive immutable Set or HashSet: fresh builder before
    // independent actual iterator, complete callback then addOne.
    b,k:=NewBuilder(ops,src.Factory());if !k{return no,false}
    it,k:=NewSourceSetIterator(src);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};a,k:=it.Next();if !k{return no,false};v,k:=f(a);if !k||!b.Add(v){return no,false}}
    return b.Result(),true
}
