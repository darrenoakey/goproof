// Scala 2.13.18 List.flatMap/flatten actual selected source
// IterableOnce callbacks, Apache-2.0. Direct strict original List builder.
package sourcewriterlist
func FlattenSourceIterable[A,B any](v List[A],foreach func(A,func(B)bool)bool)(List[B],bool){
 if !v.Known()||foreach==nil{return List[B]{},false}
 var b listBuilder[B]
 if !Forall(v,func(a A)bool{return foreach(a,func(x B)bool{b.add(x);return true})}){return List[B]{},false}
 return b.finish(),true
}
