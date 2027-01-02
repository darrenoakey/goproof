// Source: Scala 2.13.18 Iterable.scala groupMap and mutable.HashMap.
// Upstream EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/scalachamp"
// Original IterableOps.groupMap on actual retained List receiver:
// new mutable Map, key then by-name group builder, mapped value
// only after selection, independent Result closure and foreach.
func GroupMap[A,K,B any](v List[A],keys *scalachamp.Ops[K],key func(A)(K,bool),value func(A)(B,bool))(scalachamp.Map[K,List[B]],bool){
 var no scalachamp.Map[K,List[B]];if !v.Known()||key==nil||value==nil{return no,false}
 m,k:=scalachamp.NewSourceMutableLookupMap[K,*listBuilder[B]](keys);if !k{return no,false}
 for c:=v.head;c!=nil;c=c.tail{
    e,k:=c.head.(A);if !k{return no,false}
    name,k:=key(e);if !k{return no,false}
    builder,k:=m.GetOrElseUpdate(name,func()(*listBuilder[B],bool){return &listBuilder[B]{},true});if !k||builder==nil{return no,false}
    x,k:=value(e);if !k{return no,false};builder.add(x)
 }
 ops,k:=scalachamp.NewMapOps[K,List[B]](keys,Same[B,B]);if !k{return no,false}
 built,k:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory);if !k{return no,false}
 result:=&struct{built scalachamp.Map[K,List[B]]}{built}
 k=m.ForEachPair(func(p *scalachamp.SourceMutableMapPair[K,*listBuilder[B]])bool{
    name:=p.Key();b:=p.Value();if b==nil{return false};v:=b.finish()
    next,k:=result.built.Updated(name,v);if !k{return false};result.built=next;return true
 });if !k{return no,false};return result.built,true
}
