// Scala 2.13.18 immutable.List.scala492–570, Apache License 2.0.
// Actual strict filterCommon with technical callback failure separate
// from false, original all-pass/suffix sharing and no replay.
package sourcewriterlist
func FilterQualified[A any](v List[A],f func(A)(bool,bool))(List[A],bool){
 if !v.known||f==nil{return List[A]{},false}
 at:=func(c *cell)(A,bool){x,ok:=c.head.(A);return x,ok}
 ask:=func(c *cell)(bool,bool){x,known:=at(c);if !known{return false,false};return f(x)}
 start:=v.head
 for start!=nil{
    yes,known:=ask(start);if !known{return List[A]{},false};if yes{break}
    start=start.tail
 }
 if start==nil{return Nil[A](),true}
 miss:=start.tail
 for miss!=nil{
    yes,known:=ask(miss);if !known{return List[A]{},false};if !yes{break}
    miss=miss.tail
 }
 if miss==nil{return List[A]{head:start,known:true},true}
 var b listBuilder[A]
 for c:=start;c!=miss;c=c.tail{x,known:=at(c);if !known{return List[A]{},false};b.add(x)}
 next,nextToCopy:=miss.tail,miss.tail
 for next!=nil{
    yes,known:=ask(next);if !known{return List[A]{},false}
    if yes{next=next.tail;continue}
    for nextToCopy!=next{x,known:=at(nextToCopy);if !known{return List[A]{},false};b.add(x);nextToCopy=nextToCopy.tail}
    nextToCopy=next.tail;next=next.tail
 }
 b.last.tail=nextToCopy
 return b.finish(),true
}
