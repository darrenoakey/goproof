// Scala 2.13.18 actual immutable List.from selected iterator
// and private cons builder, Apache License 2.0.
package sourcewriterlist
func FromIteratorQualified[A any](next func()(A,bool,bool))(List[A],bool){
    if next==nil{return List[A]{},false}
    var out listBuilder[A]
    for{
        value,found,known:=next();if !known{return List[A]{},false}
        if !found{return out.finish(),true}
        out.add(value)
    }
}
