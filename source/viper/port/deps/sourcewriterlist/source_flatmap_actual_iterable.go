// Scala 2.13.18 immutable List.flatMap278–295, Option.iterator560–561,
// Iterator.single996–1003. EPFL and Lightbend Apache License 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/sourceoption"
// Original List.flatMap selected actual callback then concrete
// IterableOnce.iterator/hasNext/next; private cons chain before tail.
func FlatMapActualIterable[A,B any](v List[A],f func(A)(func()(bool,bool),func()(B,bool),bool))(List[B],bool){
 var no List[B];if !v.Known()||f==nil{return no,false}
 var out listBuilder[B]
 for rest:=v;!rest.IsEmpty();rest=rest.DropOne(){
  has,next,k:=f(rest.Head());if !k||has==nil||next==nil{return no,false}
  for{more,k:=has();if !k{return no,false};if !more{break};x,k:=next();if !k{return no,false};out.add(x)}
 }
 return out.finish(),true
}
type sourceOptionSingletonIterator[A any]struct{value A;consumed bool}
func(i *sourceOptionSingletonIterator[A])hasNext()(bool,bool){return !i.consumed,true}
func(i *sourceOptionSingletonIterator[A])next()(A,bool){var no A;if i.consumed{return no,false};i.consumed=true;return i.value,true}
func SourceOptionIterator[A any](opt sourceoption.Option[A])(func()(bool,bool),func()(A,bool),bool){
 if !opt.Known(){return nil,nil,false}
 if opt.IsEmpty(){return func()(bool,bool){return false,true},func()(A,bool){var no A;return no,false},true}
 i:=&sourceOptionSingletonIterator[A]{value:opt.Get()};return i.hasNext,i.next,true
}
func FlatMapActualOption[A,B any](v List[A],f func(A)(sourceoption.Option[B],bool))(List[B],bool){
 return FlatMapActualIterable(v,func(a A)(func()(bool,bool),func()(B,bool),bool){o,k:=f(a);if !k{return nil,nil,false};return SourceOptionIterator(o)})
}
