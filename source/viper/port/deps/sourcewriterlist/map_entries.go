// Scala 2.13.18 collection.MapOps generic Iterable.map and
// immutable.Iterable factory List; selected actual source Map
// iteration and private List builder, Apache License 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
func MapEntriesQualified[K,V,B any](m scalachamp.Map[K,V],f func(scalachamp.MapEntry[K,V])(B,bool))(List[B],bool){
    if !m.Valid()||f==nil{return List[B]{},false}
    var result listBuilder[B]
    if !m.Each(func(e scalachamp.MapEntry[K,V])bool{
        value,known:=f(e);if !known{return false}
        result.add(value);return true
    }){return List[B]{},false}
    return result.finish(),true
}
