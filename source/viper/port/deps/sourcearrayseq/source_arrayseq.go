// Scala 2.13.18 immutable ArraySeq.ofRef and ArrayOps.toSeq,
// ArraySeq.map, inherited StrictOptimizedIterableOps.filter.
// Copyright EPFL and Lightbend, Inc. dba Akka, Apache License 2.0.
// Actual selected immutable reference-array logical owner; no raw
// Go slice admission, JVM ClassTag/physical array backing held.
package sourcearrayseq
type sourceArray struct{values []any}
type ArraySeq[A any]struct{owner *sourceArray}
func(v ArraySeq[A])Known()bool{return v.owner!=nil}
func(v ArraySeq[A])Len()int{if !v.Known(){panic("source ArraySeq unavailable")};return len(v.owner.values)}
func(v ArraySeq[A])At(i int)(A,bool){
 var no A
 if !v.Known()||i<0||i>=len(v.owner.values){return no,false}
 value,ok:=v.owner.values[i].(A);return value,ok
}
func(v ArraySeq[A])Each(f func(A)bool)bool{
 if !v.Known()||f==nil{return false}
 for i:=0;i<v.Len();i++{a,known:=v.At(i);if !known||!f(a){return false}}
 return true
}
func(v ArraySeq[A])Values()[]A{
 if !v.Known(){panic("source ArraySeq unavailable")}
 out:=make([]A,v.Len())
 for i:=range out{a,known:=v.At(i);if !known{panic("source ArraySeq element unavailable")};out[i]=a}
 return out
}
// Selected original ArrayOps.toSeq clones the actual source array
// before unsafeWrapArray ofRef. Input must come from exact producer.
// This callback explicitly constructs the source input array first.
func FromSourceArray[A any](length int,element func(int)(A,bool))(ArraySeq[A],bool){
 if length<0||element==nil{return ArraySeq[A]{},false}
 source:=make([]A,length)
 for i:=0;i<length;i++{value,known:=element(i);if !known{return ArraySeq[A]{},false};source[i]=value}
 cloned:=make([]any,length)
 for i:=0;i<length;i++{cloned[i]=source[i]}
 return ArraySeq[A]{owner:&sourceArray{values:cloned}},true
}
func Map[A,B any](v ArraySeq[A],f func(A)(B,bool))(ArraySeq[B],bool){
 if !v.Known()||f==nil{return ArraySeq[B]{},false}
 // ArraySeq.map allocates exact new Array[Any](size), complete map.
 a:=make([]any,v.Len())
 for i:=range a{value,known:=v.At(i);if !known{return ArraySeq[B]{},false};mapped,known:=f(value);if !known{return ArraySeq[B]{},false};a[i]=mapped}
 return ArraySeq[B]{owner:&sourceArray{values:a}},true
}
func Filter[A any](v ArraySeq[A],f func(A)(bool,bool))(ArraySeq[A],bool){
 if !v.Known()||f==nil{return ArraySeq[A]{},false}
 // Actual StrictOptimizedIterableOps filter builder before iterator.
 // Private builder backing held; result is fresh even when empty.
 var builder []any
 for i:=0;i<v.Len();i++{a,known:=v.At(i);if !known{return ArraySeq[A]{},false};keep,known:=f(a);if !known{return ArraySeq[A]{},false};if keep{builder=append(builder,a)}}
 result:=make([]any,len(builder));copy(result,builder)
 return ArraySeq[A]{owner:&sourceArray{values:result}},true
}
func Same[A,B any](a ArraySeq[A],b ArraySeq[B])(bool,bool){
 if !a.Known()||!b.Known(){return false,false}
 return a.owner==b.owner,true
}
