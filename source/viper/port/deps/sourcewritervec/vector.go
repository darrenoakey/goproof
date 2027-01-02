// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra DesugarWriter.scala12–14,27,43–59 and selected actual
// Desugar.scala literal and declaredExclusiveVar constructors. Source
// effect Vector observations are independent of native slice projections.
// Shared lower retained Vector owner. The actual Scala Vector0 is
// one erased singleton across direct Silver and Gobra source calls.
// The prior exact frontend token is only a witness for that same
// canonical object, never a second lower collection identity.
// This package does not infer a source occurrence from a native slice.
package sourcewritervec

import "reflect"

// JVM Vector[+A] has one erased object across covariant views. The
// single actual lower owner retains the immutable element references;
// a typed view does not allocate a second Vector or infer identity.
type sourceWriterEffectCell struct{values []any}
type SourceWriterEffectVector[A any] struct{
    canonical any
    cell *sourceWriterEffectCell
}
// Original Scala immutable.Vector.empty returns the stable Vector0
// object. This lower private nonzero token is a single runtime owner.
type sourceCanonicalVector0 struct{sentinel byte}
var sourceCanonicalEmptyVector=&sourceCanonicalVector0{1}
func canonicalSourceVector0(canonical any)(*sourceCanonicalVector0,bool){
    if actual,ok:=canonical.(*sourceCanonicalVector0);ok{return sourceCanonicalEmptyVector,actual==sourceCanonicalEmptyVector}
    t:=reflect.TypeOf(canonical)
    if t==nil||t.Kind()!=reflect.Pointer||t.Elem().PkgPath()!="gobra-direct/ast/frontend"||
        t.Elem().Name()!="sourceAstVectorCell"||reflect.ValueOf(canonical).IsNil(){return nil,false}
    actual,ok:=canonical.(interface{IsSourceCanonicalVector0()bool})
    if !ok||!actual.IsSourceCanonicalVector0(){return nil,false}
    return sourceCanonicalEmptyVector,true
}
func CanonicalKnown(canonical any)bool{_,known:=canonicalSourceVector0(canonical);return known}
// Used at actual source Vector.empty construction sites without a
// Gobra frontend token. Empty remains the exact canonical lower cell.
func EmptySourceVector[A any]()SourceWriterEffectVector[A]{return SourceWriterEffectVector[A]{canonical:sourceCanonicalEmptyVector}}
func FromMappedResult[A any](canonical any,values []A)SourceWriterEffectVector[A]{
    actual,known:=canonicalSourceVector0(canonical);if !known{panic(Unavailable{})}
    canonical=actual
    if len(values)==0{return SourceWriterEffectVector[A]{canonical:canonical}}
    retained:=make([]any,len(values))
    for i,v:=range values{retained[i]=v}
    return SourceWriterEffectVector[A]{canonical:canonical,cell:&sourceWriterEffectCell{values:retained}}
}
type Unavailable struct{}
func(Unavailable)Error()string{return "actual source DesugarWriter effect Vector unavailable"}
func(v SourceWriterEffectVector[A])Known()bool{
    return CanonicalKnown(v.canonical)&&(v.cell==nil||len(v.cell.values)>0)
}
func(v SourceWriterEffectVector[A])retainedValues()[]A{
    if !v.Known(){panic(Unavailable{})}
    if v.cell==nil{return nil}
    out:=make([]A,len(v.cell.values))
    for i:=range out{out[i]=v.At(i)}
    return out
}
// Defensive native projection of the single erased source owner.
func(v SourceWriterEffectVector[A])Values()[]A{return v.retainedValues()}
func(v SourceWriterEffectVector[A])Len()int{
    if !v.Known(){panic(Unavailable{})}
    if v.cell==nil{return 0}
    return len(v.cell.values)
}
func Same[A,B any](a SourceWriterEffectVector[A],b SourceWriterEffectVector[B])(bool,bool){
    if !a.Known()||!b.Known()||a.canonical!=b.canonical{return false,false}
    return a.cell==b.cell,true
}
// Selected Scala Vector0/Vector1 appendedAll: empty suffix retains
// receiver; empty receiver Vector.from actual Vector retains suffix;
// fitting positive pair produces a fresh Vector1. Wider pair held.
func Concat[A any](a,b SourceWriterEffectVector[A])(SourceWriterEffectVector[A],bool){
    if !a.Known()||!b.Known()||a.canonical!=b.canonical{return SourceWriterEffectVector[A]{},false}
    if b.Len()==0{return a,true}
    if a.Len()==0{return b,true}
    if a.Len()>32||b.Len()>32||a.Len()+b.Len()>32{return SourceWriterEffectVector[A]{},false}
    return FromMappedResult(a.canonical,append(a.Values(),b.retainedValues()...)),true
}
func(v SourceWriterEffectVector[A])At(i int)A{
    if !v.Known(){panic(Unavailable{})}
    // The nil value can occur only at an actual nil-capable typed
    // producer; original typed values (including typed nil pointers)
    // retain their dynamic type in the erased cell.
    if v.cell==nil{var empty []A;return empty[i]}
    elem:=v.cell.values[i]
    if elem==nil{
        k:=reflect.TypeFor[A]().Kind()
        if k==reflect.Pointer||k==reflect.Interface||k==reflect.Slice||k==reflect.Map||k==reflect.Func||k==reflect.Chan{
            var zero A;return zero
        }
        panic(Unavailable{})
    }
    value,ok:=elem.(A);if !ok{panic(Unavailable{})}
    return value
}
// Actual source covariance from an already admitted typed Vector to
// a identical element type or implemented interface supertype. The same erased cell and
// canonical empty reference are retained; no element callback or map.
func CovariantView[A,B any](v SourceWriterEffectVector[A])(SourceWriterEffectVector[B],bool){
    a,b:=reflect.TypeFor[A](),reflect.TypeFor[B]()
    if !v.Known()||(a!=b&&(b.Kind()!=reflect.Interface||!a.Implements(b))){return SourceWriterEffectVector[B]{},false}
    return SourceWriterEffectVector[B]{canonical:v.canonical,cell:v.cell},true
}
// Actual selected Vector :+ with fitting Vector0/Vector1 result.
func AppendOne[A any](v SourceWriterEffectVector[A],value A)(SourceWriterEffectVector[A],bool){
    if !v.Known()||v.Len()>=32{return SourceWriterEffectVector[A]{},false}
    return FromMappedResult(v.canonical,append(v.Values(),value)),true
}
// Exact canonical owner check, independent of element type.
func SameCanonical[A,B any](a SourceWriterEffectVector[A],b SourceWriterEffectVector[B])bool{
    return a.Known()&&b.Known()&&a.canonical==b.canonical
}
func OwnedBy[A any](v SourceWriterEffectVector[A],canonical any)bool{
    actual,known:=canonicalSourceVector0(canonical)
    return v.Known()&&known&&v.canonical==actual
}

// Actual selected strict Vector.map. Empty source Vector is canonical;
// a completed positive map has a fresh outer Vector, even if all
// mapped values are unchanged. Internal radix/array backing is held.
func Map[A,B any](v SourceWriterEffectVector[A],f func(A)(B,bool))(SourceWriterEffectVector[B],bool){
    if !v.Known()||f==nil{return SourceWriterEffectVector[B]{},false}
    out:=make([]B,v.Len())
    for i:=range out{var known bool;out[i],known=f(v.At(i));if !known{return SourceWriterEffectVector[B]{},false}}
    return FromMappedResult(v.canonical,out),true
}

// Actual selected nonempty Vector1.tail. The singleton returns the
// canonical Vector0; positive remainder is a fresh outer Vector1.
// Wider radix backing and the empty.tail failure are not admitted here.
func Tail[A any](v SourceWriterEffectVector[A])(SourceWriterEffectVector[A],bool){
    if !v.Known()||v.Len()==0||v.Len()>32{return SourceWriterEffectVector[A]{},false}
    out:=make([]A,v.Len()-1)
    for i:=range out{out[i]=v.At(i+1)}
    return FromMappedResult(v.canonical,out),true
}

// Actual selected builder after a complete source operation on an
// already retained Vector receiver (flatMap/distinct). The result
// is canonical empty or fresh positive; inner backing is not inferred.
func BuildFrom[A,B any](v SourceWriterEffectVector[A],values []B)(SourceWriterEffectVector[B],bool){
    if !v.Known(){return SourceWriterEffectVector[B]{},false}
    return FromMappedResult(v.canonical,values),true
}
// Actual selected appendedAll of an ordered source IterableOnce
// projection. Fitting positive fresh outer, empty suffix identity.
// Callers must establish the actual iterable producer separately.
func AppendIterableResult[A any](v SourceWriterEffectVector[A],suffix []A)(SourceWriterEffectVector[A],bool){
    if !v.Known(){return SourceWriterEffectVector[A]{},false}
    if len(suffix)==0{return v,true}
    if v.Len()+len(suffix)>32{return SourceWriterEffectVector[A]{},false}
    return FromMappedResult(v.canonical,append(v.Values(),suffix...)),true
}

// Actual erased asInstanceOf[Seq[Subtype]] after selected source filter.
// Pure technical domain guard, no element conversion or new owner.
func NarrowView[A,B any](v SourceWriterEffectVector[A])(SourceWriterEffectVector[B],bool){
    a,b:=reflect.TypeFor[A](),reflect.TypeFor[B]()
    if !v.Known()||a.Kind()!=reflect.Interface||!b.Implements(a){return SourceWriterEffectVector[B]{},false}
    for i:=0;i<v.Len();i++{if _,ok:=any(v.At(i)).(B);!ok{return SourceWriterEffectVector[B]{},false}}
    return SourceWriterEffectVector[B]{canonical:v.canonical,cell:v.cell},true
}
