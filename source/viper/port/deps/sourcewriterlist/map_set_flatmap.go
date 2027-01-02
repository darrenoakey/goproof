// Scala 2.13.18 immutable Map generic Iterable.flatMap selected
// Set result to actual List with private strict builder. Apache 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
func FlatMapMapSetQualified[K,V,A any](m scalachamp.Map[K,V],f func(scalachamp.MapEntry[K,V])(scalachamp.Set[A],bool))(List[A],bool){
    if !m.Valid()||f==nil{return List[A]{},false}
    var out listBuilder[A]
    if !m.Each(func(p scalachamp.MapEntry[K,V])bool{
        set,known:=f(p);if !known||!set.Valid(){return false}
        return set.Each(func(a A)bool{out.add(a);return true})
    }){return List[A]{},false}
    return out.finish(),true
}

// Actual immutable List.flatMap of an admitted source Set. Each
// callback finishes before its result iterator; builder unpublished.
func FlatMapListSetQualified[A,B any](v List[A],f func(A)(scalachamp.Set[B],bool))(List[B],bool){
    if !v.Known()||f==nil{return List[B]{},false}
    var b listBuilder[B]
    if !Forall(v,func(a A)bool{
        set,known:=f(a);if !known||!set.Valid(){return false}
        return set.Each(func(e B)bool{b.add(e);return true})
    }){return List[B]{},false}
    return b.finish(),true
}
