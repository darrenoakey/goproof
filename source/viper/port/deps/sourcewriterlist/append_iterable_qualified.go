// Scala 2.13.18 List.appendedAll / StrictOptimizedConcat / ListBuffer.
// Selected actual non-List Iterator source witness.
package sourcewriterlist
func AppendIterableQualified[A any](left List[A],open func()(func()(bool,bool),func()(A,bool),bool))(List[A],bool){
 var no List[A];if !left.Known()||open==nil{return no,false}
 var builder listBuilder[A]
 appendFresh:=func(hasNext func()(bool,bool),next func()(A,bool))bool{
  more,k:=hasNext();if !k{return false};if !more{return true}
  fresh:=&listBuilder[A]{}
  more,k=hasNext();if !k{return false}
  if more{v,k:=next();if !k{return false};fresh.add(v);for{more,k=hasNext();if !k{return false};if !more{break};v,k:=next();if !k{return false};fresh.add(v)}}
  if fresh.head!=nil{if builder.head==nil{builder.head=fresh.head}else{builder.last.tail=fresh.head};builder.last=fresh.last};return true
 }
 rest:=left.head
 if !appendFresh(func()(bool,bool){return rest!=nil,true},func()(A,bool){var no A;if rest==nil{return no,false};v,k:=rest.head.(A);rest=rest.tail;return v,k}){return no,false}
 hasNext,next,k:=open();if !k||hasNext==nil||next==nil{return no,false}
 if !appendFresh(hasNext,next){return no,false};return builder.finish(),true
}
// Original StrictOptimizedSeqFactory.fill fresh builder then sizeHint
// (ListBuffer default no-op) and independent by-name element per index.
func FillQualified[A any](n int32,element func()(A,bool))(List[A],bool){
 if element==nil{return List[A]{},false};var b listBuilder[A]
 if n>1<<20{return List[A]{},false}
 for i:=int32(0);i<n;i++{v,k:=element();if !k{return List[A]{},false};b.add(v)}
 return b.finish(),true
}
