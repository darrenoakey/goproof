// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Scala 2.13.18 List/StrictOptimizedIterableOps, Apache 2.0.
// Actual selected parser strict unzip/zip and List tail/Options.
package sourcewriterlist
import "gobra-direct/viper/deps/sourceoption"
type unzipIdentity struct{nonzero byte}
var emptyUnzipIdentity=&unzipIdentity{1}
type Unzipped[A,B any]struct{first List[A];second List[B];identity *unzipIdentity}
func(u Unzipped[A,B])First()List[A]{return u.first}
func(u Unzipped[A,B])Second()List[B]{return u.second}
func Unzip[A,B,C any](v List[A],pair func(A)(B,C))Unzipped[B,C]{
 if !v.Known(){panic(Unavailable{})}
 if v.IsEmpty(){return Unzipped[B,C]{Nil[B](),Nil[C](),emptyUnzipIdentity}}
 var first listBuilder[B];var second listBuilder[C]
 v.Each(func(x A){a,b:=pair(x);first.add(a);second.add(b)})
 return Unzipped[B,C]{first.finish(),second.finish(),&unzipIdentity{1}}
}
func DropOne[A any](v List[A])List[A]{
 if !v.Known(){panic(Unavailable{})}
 if v.IsEmpty(){return v}
 return List[A]{head:v.head.tail,known:true}
}
func HeadOption[A any](v List[A])sourceoption.Option[A]{
 if !v.Known(){panic(Unavailable{})}
 if v.IsEmpty(){return sourceoption.None[A]()}
 value,ok:=v.head.head.(A);if !ok{panic(Unavailable{})};return sourceoption.Some(value)
}
func LastOption[A any](v List[A])sourceoption.Option[A]{
 if !v.Known(){panic(Unavailable{})}
 if v.IsEmpty(){return sourceoption.None[A]()}
 last:=v.head;for last.tail!=nil{last=last.tail}
 value,ok:=last.head.(A);if !ok{panic(Unavailable{})};return sourceoption.Some(value)
}
// The selected zip callback constructs the actual fresh source Tuple2
// before the private builder appends it; builder mutation never escapes.
func ZipWith[A,B,C any](a List[A],b List[B],pair func(A,B)C)List[C]{
 if !a.Known()||!b.Known(){panic(Unavailable{})}
 var out listBuilder[C]
 for x,y:=a.head,b.head;x!=nil&&y!=nil;x,y=x.tail,y.tail{
    first,ok:=x.head.(A);if !ok{panic(Unavailable{})}
    second,ok:=y.head.(B);if !ok{panic(Unavailable{})}
    out.add(pair(first,second))
 }
 return out.finish()
}

// Actual selected nonempty List.head for PDelimited.update.
func Head[A any](v List[A])A{
 if !v.Known()||v.IsEmpty(){panic(Unavailable{})}
 value,ok:=v.head.head.(A);if !ok{panic(Unavailable{})};return value
}

// Actual selected nonempty List.last, direct tail loop (not
// lastOption, which would allocate a different fresh Some).
func LastNonEmpty[A any](v List[A])(A,bool){
    var no A
    if !v.Known()||v.IsEmpty(){return no,false}
    c:=v.head
    for c.tail!=nil{c=c.tail}
    value,ok:=c.head.(A);return value,ok
}

// Original List.updated builds one fresh prefix and replacement
// cons, then shares the actual unchanged suffix. Invalid index is
// a technical result in this selected source caller.
func Updated[A any](v List[A],index int,elem A)(List[A],bool){
    if !v.Known()||index<0{return List[A]{},false}
    var prefix listBuilder[A]
    current:=v.head
    for i:=0;i<index&&current!=nil;i++{
        old,ok:=current.head.(A);if !ok{return List[A]{},false}
        prefix.add(old)
        current=current.tail
    }
    if current==nil{return List[A]{},false}
    replaced:=&cell{head:elem,tail:current.tail}
    if prefix.head==nil{return List[A]{head:replaced,known:true},true}
    prefix.last.tail=replaced
    return prefix.finish(),true
}
