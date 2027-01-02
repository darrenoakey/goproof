// Source: Scala 2.13.18 immutable Map.scala90,251,275–276,355–358,
// 460–464,582–587; HashMap.scala387–398. Copyright EPFL and
// Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package scalachamp

// RemoveAllCompactKeys covers the compact immutable Map -- Set source
// fold. Hashed Map's specialized removal iterator is a separate source
// dependency; only its empty-map/empty-keys no-removal paths are admitted.
func(m Map[K,V]) RemoveAllCompactKeys(keys Set[K])(Map[K,V],bool){
    if !m.Valid()||!keys.Valid()||m.ops.keys!=keys.ops{return Map[K,V]{},false}
    if m.hashed{
        if m.Len()==0||keys.Len()==0{return m,true}
        return Map[K,V]{},false
    }
    if !keys.Each(func(k K)bool{
        i,known:=m.smallIndex(k)
        if !known{return false}
        if i>=0{m.small=removeAt(m.small,i)}
        return true
    }){return Map[K,V]{},false}
    return m,true
}
