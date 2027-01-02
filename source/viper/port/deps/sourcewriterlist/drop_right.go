// Scala 2.13.18 StrictOptimizedIterableOps.dropRight273–283,
// Apache License 2.0. Actual selected List dropRight(1).
package sourcewriterlist
func DropRightOne[A any](v List[A])List[A]{
 if !v.Known(){panic(Unavailable{})}
 // Original builder and two independent iterators, lead drops one.
 var out listBuilder[A]
 lead:=DropOne(v)
 lag:=v
 for !lead.IsEmpty(){
    out.add(Head(lag))
    lag=DropOne(lag)
    lead=DropOne(lead)
 }
 return out.finish()
}
