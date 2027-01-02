// Scala2.13.18 immutable Set.collect actual selected source factories.
// Copyright EPFL/Lightbend; Apache 2.0.
package scalachamp
func SourceSetCollectActual[A,B any](src Set[A],ops *Ops[B],applyOrElse func(A)(B,bool,bool))(Set[B],bool){
    var no Set[B];if !src.Valid()||!ops.valid()||applyOrElse==nil{return no,false}
    if src.Factory()==SetFactory&&src.Len()==0{
        // EmptySet inherited generic View.Collect, knownSize=-1,
        // Set.from builder before actual iterator.collect Seek→Empty.
        view:=&struct{source Set[A];rule func(A)(B,bool,bool)}{src,applyOrElse}
        b,k:=NewBuilder(ops,SetFactory);if !k{return no,false}
        it,k:=NewSourceSetIterator(view.source);if !k{return no,false}
        cursor:=&struct{source *SourceSetIterator[A];status int}{it,0}
        more,k:=cursor.source.HasNext();if !k||more{return no,false};cursor.status=-1
        return b.Result(),true
    }
    // StrictOptimizedIterableOps.collect: actual builder, logical
    // marker then source iterator and one PF.applyOrElse per input.
    b,k:=NewBuilder(ops,src.Factory());if !k{return no,false}
    it,k:=NewSourceSetIterator(src);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};a,k:=it.Next();if !k{return no,false};v,matched,k:=applyOrElse(a);if !k||matched&&!b.Add(v){return no,false}}
    return b.Result(),true
}
