// Scala 2.13.18 IterableOnceOps.exists actual iterator.
package sourcearrayseq
func ExistsStrict[A any](v ArraySeq[A],f func(A)(bool,bool))(bool,bool){
    if !v.Known()||f==nil{return false,false};it:=sourceArrayIteratorOf(v)
    for it.hasNext(){x,k:=it.next();if !k{return false,false};yes,k:=f(x);if !k||yes{return yes,k}}
    return false,true
}
