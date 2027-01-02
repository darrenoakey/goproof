// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Selected Scala 2.13.18 immutable List source: Apache License 2.0,
// List.scala97–160,168–171,234–247,644–674. Notice and publication hold.
// One actual erased List cell across typed source covariance; no source
// occurrence inferred from arbitrary Go slices. External cells private.
package sourcewriterlist
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourceoption"
)
type cell struct{head any;tail *cell}
type List[A any]struct{head *cell;known bool}
type Unavailable struct{}
func(Unavailable)Error()string{return "actual source List unavailable"}
func Nil[A any]()List[A]{return List[A]{known:true}}
func(v List[A])Known()bool{return v.known}
func(v List[A])IsEmpty()bool{if !v.known{panic(Unavailable{})};return v.head==nil}
func Cons[A any](x A,tail List[A])List[A]{
    if !tail.known{panic(Unavailable{})}
    return List[A]{head:&cell{head:x,tail:tail.head},known:true}
}
func Same[A,B any](a List[A],b List[B])(bool,bool){
    if !a.known||!b.known{return false,false};return a.head==b.head,true
}
func CovariantView[A,B any](v List[A])(List[B],bool){
    a,b:=reflect.TypeFor[A](),reflect.TypeFor[B]()
    if !v.known||(a!=b&&(b.Kind()!=reflect.Interface||!a.Implements(b))){return List[B]{},false}
    return List[B]{head:v.head,known:true},true
}
func(v List[A])Each(f func(A)){
    if !v.known{panic(Unavailable{})}
    for c:=v.head;c!=nil;c=c.tail{value,ok:=c.head.(A);if !ok{panic(Unavailable{})};f(value)}
}
func(v List[A])Values()[]A{
    var values []A;v.Each(func(x A){values=append(values,x)});return values
}
func(v List[A])Len()int{
    n:=0;v.Each(func(A){n++});return n
}
// Actual strict List constructor builder; no public mutable cell or
// arbitrary slice certification. Actual source call site supplies items
// at the original callback/iterator demand, unpublished tail links.
type listBuilder[A any]struct{head,last *cell}
func(b *listBuilder[A])add(x A){
    c:=&cell{head:x}
    if b.head==nil{b.head=c}else{b.last.tail=c};b.last=c
}
func(b *listBuilder[A])finish()List[A]{return List[A]{head:b.head,known:true}}
func Map[A,B any](v List[A],f func(A)B)List[B]{
    var b listBuilder[B];v.Each(func(x A){b.add(f(x))});return b.finish()
}
// Actual List ++ List uses :::, shares right tail, empty side identity.
func Concat[A any](left,right List[A])List[A]{
    if !left.known||!right.known{panic(Unavailable{})}
    if left.head==nil{return right};if right.head==nil{return left}
    var b listBuilder[A];left.Each(b.add);b.last.tail=right.head;return b.finish()
}
// Actual List ++ concrete Vector uses strict generic builder (not :::).
// Distinct fresh positive List even if Vector0; Nil only when both empty.
func AppendVector[A any](left List[A],right sourcewritervec.SourceWriterEffectVector[A])List[A]{
    if !right.Known(){panic(Unavailable{})}
    var b listBuilder[A];left.Each(b.add)
    for i:=0;i<right.Len();i++{b.add(right.At(i))}
    return b.finish()
}

// Actual List.flatMap with selected concrete Vector callback: each
// callback before iterator, fresh result cons in source order. Unknown
// technical callback aborts; no partial list is published.
func FlatMapVector[A,B any](v List[A],f func(A)(sourcewritervec.SourceWriterEffectVector[B],bool))(List[B],bool){
    if !v.known{return List[B]{},false}
    var out listBuilder[B]
    for c:=v.head;c!=nil;c=c.tail{
        elem,ok:=c.head.(A);if !ok{return List[B]{},false}
        xs,known:=f(elem);if !known||!xs.Known(){return List[B]{},false}
        for i:=0;i<xs.Len();i++{out.add(xs.At(i))}
    }
    return out.finish(),true
}

// Actual Scala List.filterCommon noneIn/allIn/partialFill: no callback
// replay, original final passing suffix shared, preceding runs copied
// only after first miss. Original List.scala492–570.
func Filter[A any](v List[A],f func(A)bool)List[A]{
    if !v.known{panic(Unavailable{})}
    at:=func(c *cell)A{x,ok:=c.head.(A);if !ok{panic(Unavailable{})};return x}
    start:=v.head
    for start!=nil&&!f(at(start)){start=start.tail}
    if start==nil{return Nil[A]()}
    miss:=start.tail
    for miss!=nil&&f(at(miss)){miss=miss.tail}
    if miss==nil{return List[A]{head:start,known:true}}
    var b listBuilder[A]
    for c:=start;c!=miss;c=c.tail{b.add(at(c))}
    next,nextToCopy:=miss.tail,miss.tail
    for next!=nil{
        if f(at(next)){next=next.tail;continue}
        for nextToCopy!=next{b.add(at(nextToCopy));nextToCopy=nextToCopy.tail}
        nextToCopy=next.tail;next=next.tail
    }
    b.last.tail=nextToCopy
    return b.finish()
}
// Actual erased asInstanceOf[Seq[Subtype]] after known source filter.
// Technical guard only, no new List or element conversion/callback.
func NarrowView[A,B any](v List[A])(List[B],bool){
    a,b:=reflect.TypeFor[A](),reflect.TypeFor[B]()
    if !v.known||a.Kind()!=reflect.Interface||!b.Implements(a){return List[B]{},false}
    for c:=v.head;c!=nil;c=c.tail{if _,ok:=c.head.(B);!ok{return List[B]{},false}}
    return List[B]{head:v.head,known:true},true
}
// Actual List.flatMap when the original callback's concrete Seq family
// varies by known source branch. Caller supplies actual ordered iteration
// over its retained List/Vector, no arbitrary native slice accepted.
func FlatMapSeq[A,B any](v List[A],f func(A)(List[B],sourcewritervec.SourceWriterEffectVector[B],bool))(List[B],bool){
    if !v.known{return List[B]{},false}
    var out listBuilder[B]
    for c:=v.head;c!=nil;c=c.tail{
        x,ok:=c.head.(A);if !ok{return List[B]{},false}
        list,vector,known:=f(x)
        if !known||list.Known()==vector.Known(){return List[B]{},false}
        if list.Known(){list.Each(out.add)}else{for i:=0;i<vector.Len();i++{out.add(vector.At(i))}}
    }
    return out.finish(),true
}

// Actual selected List.flatMap outer builder consuming existing native
// inner callback projections once; only outer List is source-owned.
// No inner Seq owner inferred from the native slice.
func FlatMapProjected[A,B any](v List[A],f func(A)[]B)List[B]{
    var out listBuilder[B]
    v.Each(func(a A){for _,b:=range f(a){out.add(b)}})
    return out.finish()
}

// Original StrictOptimizedSeqOps.distinctBy selected identity-key
// callback, fresh List builder after each admitted membership result.
// No public mutable builder or callback escape.
func DistinctQualified[A any](v List[A],add func(A)(bool,bool))(List[A],bool){
    if !v.known||add==nil{return List[A]{},false}
    var out listBuilder[A]
    for c:=v.head;c!=nil;c=c.tail{
        value,ok:=c.head.(A);if !ok{return List[A]{},false}
        included,known:=add(value);if !known{return List[A]{},false}
        if included{out.add(value)}
    }
    return out.finish(),true
}

// Actual List.collect selected partial function: complete strict
// source traversal and new builder result, no List.filter identity
// or arbitrary raw collection promotion.
func Collect[A,B any](v List[A],f func(A)(B,bool))List[B]{
    if !v.known||f==nil{panic(Unavailable{})}
    var out listBuilder[B]
    v.Each(func(a A){b,matched:=f(a);if matched{out.add(b)}})
    return out.finish()
}
// Actual List :+ selected immutable append, fresh result, no
// mutable published tail or intermediate source collection.
func AppendOne[A any](v List[A],value A)List[A]{
    if !v.known{panic(Unavailable{})}
    var out listBuilder[A];v.Each(out.add);out.add(value);return out.finish()
}

// Actual List.flatMap callback returns Some/None as IterableOnce;
// complete callback before the selected one/zero element iteration.
func FlatMapOption[A,B any](v List[A],f func(A)sourceoption.Option[B])(List[B],bool){
    if !v.known||f==nil{return List[B]{},false}
    var result listBuilder[B]
    for c:=v.head;c!=nil;c=c.tail{
        a,ok:=c.head.(A);if !ok{return List[B]{},false}
        opt:=f(a);if !opt.Known(){return List[B]{},false}
        if opt.IsDefined(){result.add(opt.Get())}
    }
    return result.finish(),true
}

// Actual immutable List.from(View.FlatMap(valueView, Option callback))
// knownSize0 returns Nil; otherwise retained source iterator advances,
// callback creates Some or None, then private fresh cons before next.
// Pull producer cannot retain or mutate the private List builder.
func FlatMapOptionIterator[A,B any](next func()(A,bool,bool),f func(A)(sourceoption.Option[B],bool))(List[B],bool){
    if next==nil||f==nil{return List[B]{},false}
    var out listBuilder[B]
    for{
        v,present,known:=next();if !known{return List[B]{},false}
        if !present{return out.finish(),true}
        mapped,known:=f(v);if !known||!mapped.Known(){return List[B]{},false}
        if !mapped.IsEmpty(){out.add(mapped.Get())}
    }
}
