// Scala 2.13.18 StrictOptimizedIterableOps.zip, Apache License 2.0.
// Actual selected strict List receiver + source LazyList iterator.
// No mutable builder callback is exposed.
package sourcewriterlist
func ZipWithIterator[A,B,C any](a List[A],hasNext func()(bool,bool),next func()(B,bool),pair func(A,B)C)(List[C],bool){
 if !a.Known()||hasNext==nil||next==nil||pair==nil{return List[C]{},false}
 var out listBuilder[C]
 for left:=a;!left.IsEmpty();left=DropOne(left){
    yes,known:=hasNext();if !known{return List[C]{},false};if !yes{break}
    a:=Head(left)
    b,known:=next();if !known{return List[C]{},false}
    out.add(pair(a,b))
 }
 return out.finish(),true
}
