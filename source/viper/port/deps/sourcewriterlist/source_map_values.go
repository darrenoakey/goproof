// Scala 2.13.18 Map values view iterator then immutable List.from,
// selected compact/HashMap value traversal, Apache-2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
type sourceMapValueView[K,V any]struct{underlying scalachamp.Map[K,V]}
func SourceMapValuesToList[K,V any](m scalachamp.Map[K,V])(List[V],bool){
 if !m.Valid(){return List[V]{},false}
 view:=&sourceMapValueView[K,V]{m}
 var b listBuilder[V]
 if !view.underlying.Each(func(p scalachamp.MapEntry[K,V])bool{b.add(p.Value);return true}){return List[V]{},false}
 return b.finish(),true
}
