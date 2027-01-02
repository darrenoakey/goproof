// Scala 2.13.18 mutable Set.scala118, Factory.scala103/285–286,
// mutable HashSet.scala38–98/409–428/443–446, Builder.scala68–71
// and Growable.scala57–65. Apache License 2.0, EPFL/Lightbend.
package scalachamp
// Actual selected mutable.Set(List: _*) factory delegates HashSet.from.
// Source List positive knownSize -1, Nil knownSize0, both default16.
// addAll sizeHint(-1) no call; Nil sizeHint(0) targets8, no grow.
func NewSourceListMutableSet[K any](knownSize int,next func()(K,bool,bool),ops *Ops[K])(*SourceDistinctSet[K],bool){
 if next==nil||knownSize!=0&&knownSize!=-1{return nil,false}
 set,k:=NewSourceDistinctSet(ops);if !k{return nil,false}
 for{
   value,present,known:=next();if !known{return nil,false}
   if !present{return set,true}
   if knownSize==0{return nil,false}
   // Original Growable.addAll iterator and addOne invokes add exactly
   // once; result Boolean ignored, actual set retained.
   _,known=set.Add(value);if !known{return nil,false}
 }
}
func(x *SourceDistinctSet[K])Contains(key K)(bool,bool){
 if x==nil||x.self!=x||x.seen==nil{return false,false}
 seen:=x.seen
 raw,k:=seen.keys.hash(key);if !k{return false,false}
 h:=mutableImprove(raw)
 n:=seen.table[seen.bucket(h)]
 // Original Node.findNode tests equal hash then query == stored,
 // then tail null or stored hash > query terminates.
 for n!=nil{
   if n.hash==h{eq,k:=seen.keys.equal(key,n.key);if !k||eq{return eq,k}}
   if n.next==nil||n.hash>h{return false,true}
   n=n.next
 }
 return false,true
}
