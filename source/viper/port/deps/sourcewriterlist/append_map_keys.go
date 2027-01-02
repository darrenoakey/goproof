// Scala 2.13.18 List.appendedAll / StrictOptimizedConcat, Map.keys.
// Upstream EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
func AppendMapKeys[K,V any](left List[K],keys *scalachamp.SourceMapKeySet[K,V])(List[K],bool){
 var no List[K];if !left.Known()||keys==nil{return no,false}
 // Original non-List right Iterable: fresh strict List builder,
 // append left complete then obtain actual Map keys iterator.
 var builder listBuilder[K]
 // ListBuffer.addAll creates a fresh nested ListBuffer from the
 // already obtained iterator after its independent initial hasNext.
 appendFresh:=func(hasNext func()(bool,bool),next func()(K,bool))bool{
    more,k:=hasNext();if !k{return false};if !more{return true}
    fresh:=&listBuilder[K]{}
    more,k=hasNext();if !k{return false}
    if more{v,k:=next();if !k{return false};fresh.add(v);for{more,k=hasNext();if !k{return false};if !more{break};v,k:=next();if !k{return false};fresh.add(v)}}
    if fresh.head!=nil{if builder.head==nil{builder.head=fresh.head}else{builder.last.tail=fresh.head};builder.last=fresh.last};return true
 }
 rest:=left.head
 if !appendFresh(func()(bool,bool){return rest!=nil,true},func()(K,bool){var no K;if rest==nil{return no,false};v,k:=rest.head.(K);rest=rest.tail;return v,k}){return no,false}
 it,k:=keys.Iterator();if !k{return no,false}
 if !appendFresh(it.HasNext,it.Next){return no,false};return builder.finish(),true
}
