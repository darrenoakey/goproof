// Scala 2.13.18 immutable Set/HashSet concat selected ordinary
// List or Vector suffix iterator. Copyright EPFL/Lightbend; Apache 2.0.
package scalachamp
func ConcatNonemptyOrdinaryIterator[A any](left Set[A],open func()(func()(bool,bool),func()(A,bool),bool))(Set[A],bool){
    var no Set[A]
    if !left.Valid()||left.Len()==0||open==nil{return no,false}
    // Actual positive receiver original selected ordinary IterableOnce
    // branch, never substitute HashSet-specific concat for a Seq.
    has,next,k:=open();if !k||has==nil||next==nil{return no,false}
    if left.hashed{
        current:=left.root
        for{
            more,k:=has();if !k{return no,false};if !more{return left,true}
            v,k:=next();if !k{return no,false};raw,k:=left.ops.hash(v);if !k{return no,false}
            current,k=updated(current,left.ops,item[A]{value:v,raw:raw},0,false);if !k{return no,false}
            if current!=left.root{
                mutable:=slot(improve(raw),0)
                for{
                    more,k:=has();if !k{return no,false};if !more{break}
                    v,k:=next();if !k{return no,false};raw,k:=left.ops.hash(v);if !k{return no,false}
                    current,mutable,k=concatShallowUpdate(current,left.ops,item[A]{value:v,raw:raw},0,mutable);if !k{return no,false}
                }
                return Set[A]{ops:left.ops,hashed:true,root:current},true
            }
        }
    }
    result:=left
    for{more,k:=has();if !k{return no,false};if !more{return result,true};v,k:=next();if !k{return no,false};result,k=result.Add(v);if !k{return no,false}}
}
