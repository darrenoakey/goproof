// Scala 2.13.18 immutable Set iterator and actual List.from
// selected source private builder, Apache License 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
func SetToList[A any](v scalachamp.Set[A])(List[A],bool){
    if !v.Valid(){return List[A]{},false}
    var out listBuilder[A]
    if !v.Each(func(a A)bool{out.add(a);return true}){return List[A]{},false}
    return out.finish(),true
}
