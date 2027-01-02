// Scala2.13.18 immutable Map.concat selected actual Map suffix.
// Copyright EPFL/Lightbend; Apache 2.0. Logical source cursor/builder.
package scalachamp
type sourceMapConcatIterator[K,V any]struct{
    current *SourceMapPairIterator[K,V]
    suffix Map[K,V]
    pending,checked,done bool
}
func(i *sourceMapConcatIterator[K,V])hasNext()(bool,bool){
    if i.checked{return true,true};if i.done{return false,true}
    more,k:=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}
    if i.pending{
        i.current,k=NewSourceMapPairIterator(i.suffix);if !k{return false,false};i.pending=false
        more,k=i.current.HasNext();if !k{return false,false};if more{i.checked=true;return true,true}
    }
    i.current=nil;i.done=true;return false,true
}
func(i *sourceMapConcatIterator[K,V])next()(*SourceMapPair[K,V],bool){
    more,k:=i.hasNext();if !k||!more{return nil,false};i.checked=false;return i.current.Next()
}
func SourceMapConcatActual[K,V any](left,right Map[K,V])(Map[K,V],bool){
    var no Map[K,V];if !left.Valid()||!right.Valid()||left.ops!=right.ops{return no,false}
    if left.hashed&&right.hashed{
        // Original optimized concrete HashMap concatenation unchanged.
        result,_,k:=MapConcat(left,right);return result,k
    }
    if left.hashed{
        // Actual other Map.isEmpty before fresh accum and independent
        // compact default foreachEntry, actual fresh binding iterator.
        if right.Len()==0{return left,true}
        current:=left.root;changed:=false;var mutable uint32
        it,k:=NewSourceMapPairIterator(right);if !k{return no,false}
        for{
            more,k:=it.HasNext();if !k{return no,false};if !more{break}
            p,k:=it.Next();if !k||p==nil{return no,false}
            raw,k:=left.ops.keys.hash(p.Key);if !k{return no,false};item:=mapItem[K,V]{entry:MapEntry[K,V]{p.Key,p.Value},raw:raw}
            if !changed{
                next,k:=mapUpdated(current,left.ops,item,0,false);if !k{return no,false}
                if next!=current{changed=true;mutable=slot(improve(raw),0);current=next}
            }else{
                current,mutable,k=mapConcatShallowUpdate(current,left.ops,item,0,mutable);if !k{return no,false}
            }
        }
        if !changed{return left,true}
        return Map[K,V]{ops:left.ops,hashed:true,root:current},true
    }
    if left.Len()==0{return right,true} // actual EmptyMap.concat immutable Map
    // Map1–4 generic MapOps.concat -> View.Concat -> Map.from:
    // left.isEmpty false short-circuits second isEmpty; builder then
    // actual prefix iterator and by-name deferred suffix iterator.
    builder,k:=NewMapBuilder(left.ops,SmallMapFactory);if !k{return no,false}
    first,k:=NewSourceMapPairIterator(left);if !k{return no,false}
    it:=&sourceMapConcatIterator[K,V]{current:first,suffix:right,pending:true}
    for{more,k:=it.hasNext();if !k{return no,false};if !more{break};p,k:=it.next();if !k||p==nil||!builder.Add(p.Key,p.Value){return no,false}}
    return builder.Result(),true
}
