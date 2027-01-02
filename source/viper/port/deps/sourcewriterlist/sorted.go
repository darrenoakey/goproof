// Scala 2.13.18 SeqOps.sorted 719–736, immutable List builder.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
package sourcewriterlist
import "gobra-direct/viper/deps/timsort"
func Sorted[A any](v List[A],compare func(A,A)int)(List[A],bool){
    if !v.Known()||compare==nil{return List[A]{},false}
    n:=v.Len()
    if !timsort.SourceLength(n){return List[A]{},false}
    var b listBuilder[A]
    if n==1{
        head,ok:=v.head.head.(A);if !ok{return List[A]{},false}
        b.add(head)
    }else if n>1{
        arr:=make([]A,n);i:=0
        v.Each(func(a A){arr[i]=a;i++})
        timsort.Sort(arr,compare)
        for _,a:=range arr{b.add(a)}
    }
    return b.finish(),true
}
