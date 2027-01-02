// Original Scala strict List.map fresh immediate builder append.
// Apache License 2.0. Selected actual iterator projection must be
// independently source-qualified by concrete caller. No identity is
// inferred for the originating projected collection.
package sourcewriterlist
func MapProjectedQualified[A,B any](v []A,f func(A)(B,bool))(List[B],bool){
 if f==nil{return List[B]{},false}
 var out listBuilder[B]
 for _,a:=range v{b,known:=f(a);if !known{return List[B]{},false};out.add(b)}
 return out.finish(),true
}
