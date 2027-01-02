// Scala 2.13.18 LinearSeq.apply selected actual List indexed
// traversal; out-of-range diagnostics held, Apache License 2.0.
package sourcewriterlist
func At[A any](v List[A],i int)(A,bool){
    var no A
    if !v.Known()||i<0{return no,false}
    c:=v.head
    for i>0&&c!=nil{c=c.tail;i--}
    if c==nil{return no,false}
    value,known:=c.head.(A);return value,known
}
