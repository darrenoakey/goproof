// Source: Scala 2.13.18 collection.Set.scala185 and immutable
// HashSet.scala339–343, copyright EPFL and Lightbend, Inc. dba Akka;
// Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
package scalachamp

// Intersect is actual SetOps.intersect(that) = this.filter(that).
// HashSet's override delegates to that source, then its own filterImpl
// uses the reviewed bitmap/collision traversal. No iteration-order
// filter shortcut or cross-domain stored hash assumptions.
func(s Set[A]) Intersect(other Set[A])(Set[A],bool){
    if !s.Valid()||!other.Valid()||s.ops!=other.ops{return Set[A]{},false}
    return s.Filter(other.Contains,false)
}
