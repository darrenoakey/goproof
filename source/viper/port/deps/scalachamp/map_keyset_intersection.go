// Source: Scala 2.13.18 collection.Map.scala190–220, immutable
// Map.scala142–148, HashMap.scala58–75, immutable Set.scala97–114,
// Iterable.scala401, Set.scala185. Copyright EPFL and Lightbend,
// Inc. dba Akka; Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
package scalachamp

// SourceMapKeySetIntersectionEmpty is the exact selected terminal
// (left.keys.toSet & right.keys.toSet).isEmpty operation. The source
// nonempty .keys.toSet retains an ImmutableKeySet / HashKeySet wrapper;
// it does NOT eagerly build a Set of keys. For this terminal projection,
// keep actual Map owners and key representatives through the actual
// filter/intersect operation. No key reference guessed from content.
// No escaping wrapper identity or general keySet API claim.
func SourceMapKeySetIntersectionEmpty[K,L,R any](left Map[K,L],right Map[K,R])(bool,bool){
    if !left.Valid()||!right.Valid()||left.ops.keys!=right.ops.keys{return false,false}
    // Set.from recognizes knownSize == 0 before wrapper reuse,
    // hence an empty map keySet.toSet gives canonical EmptySet.
    if left.Len()==0{return true,true}
    contains:=func(key K)(bool,bool){
        if right.Len()==0{return false,true} // actual canonical EmptySet.contains
        return right.Contains(key) // GenKeySet delegates to its actual Map
    }
    if left.hashed{
        // HashKeySet.filter overrides generic Set.filter using the
        // owning HashMap.filter(kv => pred(kv._1)); keep its exact
        // bitmap/collision traversal and stored entries.
        filtered,known:=left.Filter(func(kv MapEntry[K,L])(bool,bool){
            return contains(kv.Key)
        },false)
        if !known{return false,false}
        return filtered.Len()==0,true
    }
    // ImmutableKeySet inherits Iterable.filter, fromSpecific(FilterView)
    // and the generic Set factory. Iterate the actual Map key projection,
    // predicate before builder add, not an eager prebuilt Set and not
    // short-circuiting as soon as a single match is found.
    b,known:=NewBuilder(left.ops.keys,SetFactory)
    if !known{return false,false}
    if !left.Each(func(kv MapEntry[K,L])bool{
        found,known:=contains(kv.Key)
        if !known{return false}
        return !found||b.Add(kv.Key)
    }){return false,false}
    return b.Result().Len()==0,true
}
