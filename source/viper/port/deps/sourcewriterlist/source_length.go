// Scala 2.13.18 List.length direct tail traversal, Apache License 2.0.
package sourcewriterlist
func SourceListLength[A any](v List[A])(int32,bool){
 if !v.Known(){return 0,false}
 var n int32
 for c:=v.head;c!=nil;c=c.tail{n++}
 return n,true
}
