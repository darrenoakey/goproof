// Scala 2.13.18 immutable List.equals, List.hashCode / MurmurHash3.listHash.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
// Retained List cells only, same-family comparison; mixed Seq held.
package sourcewriterlist
import "gobra-direct/viper/deps/scalavalue"
func Equal[A any](a,b List[A],equal func(A,A)(bool,bool))(bool,bool){
    if !a.Known()||!b.Known()||equal==nil{return false,false}
    x,y:=a.head,b.head
    for{
        // Original tail-recursive listEq tests shared tail reference
        // before either isEmpty, every step, not only root.
        if x==y{return true,true}
        xEmpty,yEmpty:=x==nil,y==nil
        if xEmpty||yEmpty{return xEmpty&&yEmpty,true}
        xv,ok:=x.head.(A);if !ok{return false,false}
        yv,ok:=y.head.(A);if !ok{return false,false}
        same,known:=equal(xv,yv);if !known||!same{return same,known}
        x,y=x.tail,y.tail
    }
}
func Hash[A any](v List[A],hash func(A)(uint32,bool))(uint32,bool){
    if !v.Known()||hash==nil{return 0,false}
    var fields []uint32
    // Original MurmurHash3.listHash visits each head exactly once in
    // order. Existing strict hash law uses these completed callbacks.
    for c:=v.head;c!=nil;c=c.tail{
        x,ok:=c.head.(A);if !ok{return 0,false}
        h,known:=hash(x);if !known{return 0,false};fields=append(fields,h)
    }
    return scalavalue.ScalaStrictSeqValueHash(fields),true
}

// Actual List.forall short-circuit, no arbitrary native receiver.
func Forall[A any](v List[A],f func(A)bool)bool{
    if !v.Known()||f==nil{return false}
    for c:=v.head;c!=nil;c=c.tail{
        e,ok:=c.head.(A);if !ok||!f(e){return false}
    }
    return true
}
// Actual List.map successful callback before fresh unpublished cons;
// technical callback failure never publishes a partial list.
func MapQualified[A,B any](v List[A],f func(A)(B,bool))(List[B],bool){
    if !v.Known()||f==nil{return List[B]{},false}
    var out listBuilder[B]
    for c:=v.head;c!=nil;c=c.tail{
        a,ok:=c.head.(A);if !ok{return List[B]{},false}
        value,known:=f(a);if !known{return List[B]{},false};out.add(value)
    }
    return out.finish(),true
}
