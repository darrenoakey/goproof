// Scala2.13.18 Map.keySet original SetOps.union -> View.Concat ->
// immutable.Set.from. Copyright EPFL/Lightbend; Apache 2.0.
package scalachamp
type sourceMapKeyConcatIterator[K,V any]struct{
    current *SourceMapKeyIterator[K,V]
    suffix *SourceMapKeySet[K,V]
    checked,done bool
}
func(i *sourceMapKeyConcatIterator[K,V])hasNext()(bool,bool){
    if i.checked{return true,true}
    if i.done{return false,true}
    if i.current!=nil{
        more,k:=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}
    }
    // ConcatIterator tail cell invokes by-name right.iterator only
    // after current.hasNext was false. No eager suffix iterator.
    if i.suffix!=nil{
        current,k:=i.suffix.Iterator();if !k{return false,false};i.current=current;i.suffix=nil
        more,k:=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}
    }
    i.current=nil;i.done=true;return false,true
}
func(i *sourceMapKeyConcatIterator[K,V])next()(K,bool){
    var no K;more,k:=i.hasNext();if !k||!more{return no,false};i.checked=false;return i.current.Next()
}
func SourceMapKeySetUnion[K,V any](a,b Map[K,V],ops *Ops[K])(Set[K],bool){
    var no Set[K]
    if !a.Valid()||!b.Valid()||!ops.valid(){return no,false}
    // Original keys.keySet then independent values.keySet. HashMap
    // zero's canonical Set.empty is represented only logically.
    left,k:=NewSourceMapKeySet(a);if !k{return no,false}
    right,k:=NewSourceMapKeySet(b);if !k{return no,false}
    // Neither live key view is concrete compact Set1–4: generic
    // SetOps.concat passes View.Concat to immutable Set.from.
    // That view's knownSize is left then right; exactly zero skips
    // builder and both iterators.
    leftSize,rightSize:=left.owner.Len(),right.owner.Len()
    if leftSize==0&&rightSize==0{return Empty(ops,SetFactory)}
    builder,k:=NewBuilder(ops,SetFactory);if !k{return no,false}
    first,k:=left.Iterator();if !k{return no,false}
    it:=&sourceMapKeyConcatIterator[K,V]{current:first,suffix:right}
    for{more,k:=it.hasNext();if !k{return no,false};if !more{break};v,k:=it.next();if !k||!builder.Add(v){return no,false}}
    return builder.Result(),true
}
