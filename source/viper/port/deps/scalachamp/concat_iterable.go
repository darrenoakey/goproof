// Scala 2.13.18 Set.scala224–235, immutable.HashSet.scala145–167,
// Apache License 2.0 (EPFL and Lightbend, Inc.).
// Selected actual ordered non-Set iterable suffix. The caller retains
// the original source List/Vector; values are its defensive iterator
// projection, not an invented Set or source collection identity.
package scalachamp
func ConcatOrderedIterable[A any](left Set[A],values []A)(Set[A],bool){
 var no Set[A]
 if !left.Valid(){return no,false}
 if left.hashed{
    // Actual non-HashSet iterator branch: hash each element once,
    // immutable update until first changed root; then shallow updates
    // with the original mutation mask through the remaining iterator.
    current:=left.root
    changed:=false
    var mutable uint32
    for _,v:=range values{
        raw,ok:=left.ops.hash(v);if !ok{return no,false}
        d:=item[A]{value:v,raw:raw}
        if !changed{
            next,ok:=updated(current,left.ops,d,0,false);if !ok{return no,false}
            if next!=current{changed=true;mutable=slot(improve(raw),0);current=next}
        }else{
            current,mutable,ok=concatShallowUpdate(current,left.ops,d,0,mutable)
            if !ok{return no,false}
        }
    }
    if !changed{return left,true}
    return Set[A]{ops:left.ops,hashed:true,root:current},true
 }
 if len(left.small)==0{
    // EmptySet inherited SetOps.concat uses Set.from(View.Concat),
    // actual builder before iteration, no fabricated compact Set suffix.
    builder,known:=NewBuilder(left.ops,SetFactory);if !known{return no,false}
    for _,v:=range values{if !builder.Add(v){return no,false}}
    return builder.Result(),true
 }
 // Actual Set1-4 optimized loop uses immutable incl even when a
 // later insertion promotes the original result to HashSet.
 result:=left
 for _,v:=range values{
    var known bool
    result,known=result.Add(v);if !known{return no,false}
 }
 if result.Len()==left.Len(){return left,true}
 return result,true
}
