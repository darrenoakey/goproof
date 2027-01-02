// Scala2.13.18 immutable HashMapBuilder.addAll actual selected Map
// receiver. Copyright EPFL/Lightbend; Apache 2.0.
package scalachamp
func(b *MapBuilder[K,V])AddHashBuilderSourceMap(xs Map[K,V])bool{
    if b==nil||!b.state.Valid()||!b.state.hashed||!xs.Valid()||b.state.ops!=xs.ops{return false}
    // Actual HashMapBuilder.addAll: HashMap uses original cached hash
    // in CHAMP cursor order; generic immutable compact Map delegates
    // foreachEntry (default actual binding iterator).
    if xs.hashed{
        cur,k:=NewSourceMapValueIterator(xs);if !k{return false}
        for{
            more,k:=cur.HasNext();if !k{return false};if !more{return true}
            n:=cur.currentValueNode;index:=cur.currentValueCursor
            if n==nil||index>=len(n.data){return false}
            item:=n.data[index]
            state,k:=b.state.putItem(item,true);if !k{return false};b.state=state
            cur.currentValueCursor++
        }
    }
    it,k:=NewSourceMapPairIterator(xs);if !k{return false}
    for{more,k:=it.HasNext();if !k{return false};if !more{return true};p,k:=it.Next();if !k||p==nil||!b.Add(p.Key,p.Value){return false}}
}
