// Pinned Gobra Program.scala:103–111, Scala 2.13.18 Ordering.String,
// immutable.TreeSet.concat and RedBlackTree update/lookup/union.
// Dormant actual source mergeProxies body; no transitive cache selection.
package internal

import (
    "gobra-direct/frontend/sourcebase/scalasorted"
    "unicode/utf16"
    "unicode/utf8"
)

func sourceStringOrderingCompare(a,b string)(int,bool){
    if !utf8.ValidString(a)||!utf8.ValidString(b){return 0,false}
    x,y:=utf16.Encode([]rune(a)),utf16.Encode([]rune(b))
    const maxJVMStringUnits=int64(1<<31-1)
    if int64(len(x))>maxJVMStringUnits||int64(len(y))>maxJVMStringUnits{return 0,false}
    for i:=0;i<len(x)&&i<len(y);i++{
        if x[i]!=y[i]{return int(x[i])-int(y[i]),true}
    }
    return len(x)-len(y),true
}

// One immutable Ops object for the actual global Scala Ordering.String
// singleton. Native String values do not preserve JVM String references:
// NEVER infer reference equality from value equality. Instead omit the
// RB.update key-eq optimization on this narrow pure String domain.
// On valid String values compareTo is total and pure; if source eq was
// true, compare returns zero and the update returns exactly its old node
// before any allocation or changed wrapper. Thus no observable result
// or tree identity differs by evaluating that pure comparison. Invalid
// native UTF8 is a technical refusal, not a substituted source String.
var scopedSourceStringOrdering=func()*scalasorted.Ops[string]{
    ops,ok:=scalasorted.NewOps(
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return false,true
        },sourceStringOrderingCompare)
    if !ok{panic("invalid static source String ordering")}
    return ops
}()

// Each original implicit Ordering.ordered[MemberProxy] invocation
// constructs a DISTINCT anonymous Ordering, even with the same functions.
func newScopedSourceMemberProxyOrdering()(*scalasorted.Ops[MemberProxy],bool){
    return scalasorted.NewOps(
        func(a,b MemberProxy)(bool,bool){return ScopedSourceInternalProxySame(a,b)},
        func(a,b MemberProxy)(int,bool){return ScopedSourceInternalProxyCompare(a,b)})
}
func scopedSourceMemberProxySet(values []MemberProxy)(scalasorted.Set[MemberProxy],bool){
    ops,ok:=newScopedSourceMemberProxyOrdering()
    if !ok{return scalasorted.Set[MemberProxy]{},false}
    return scalasorted.FromSeq(values,ops)
}
func scopedSourceStringSet(values []string)(scalasorted.Set[string],bool){
    // The source name domain is decoded valid native strings, not
    // native invalid UTF8 or unknown JVM surrogate occurrences.
    for _,v:=range values{if !utf8.ValidString(v){return scalasorted.Set[string]{},false}}
    return scalasorted.FromSeq(values,scopedSourceStringOrdering)
}

// Actual source:
// (l.getOrElse(SortedSet.empty) ++ r.getOrElse(SortedSet.empty))
// .foldLeft((SortedSet.empty[MemberProxy], SortedSet.empty[String]))(...)._1
// Option absence is explicit; unknown is not absence. All allocations
// of actual fresh source Ordering remain at their original call points.
func scopedLookupMergeProxies(left scalasorted.Set[MemberProxy],leftFound bool,
    right scalasorted.Set[MemberProxy],rightFound bool,
) (scalasorted.Set[MemberProxy],bool){
    var zero scalasorted.Set[MemberProxy]
    var ok bool
    if !leftFound{left,ok=scopedSourceMemberProxySet(nil);if !ok{return zero,false}}
    if !rightFound{right,ok=scopedSourceMemberProxySet(nil);if !ok{return zero,false}}
    union,ok:=scalasorted.Concat(left,right)
    if !ok{return zero,false}
    res,ok:=scopedSourceMemberProxySet(nil)
    if !ok{return zero,false}
    names,ok:=scopedSourceStringSet(nil)
    if !ok{return zero,false}
    if !union.Each(func(x MemberProxy)bool{
        name:=x.GetName()
        if !utf8.ValidString(name){return false}
        exists,known:=names.Contains(name)
        if !known{return false}
        if exists{
            // Source rejects a duplicate non-predicate method and
            // lazily formats the proxy in its LogicException text.
            // That exact formatting domain is not admitted yet; fail
            // technically, never treat it as acceptable or fabricate
            // the source diagnostic. Predicate duplicate keeps first.
            if _,predicate:=x.(PredicateProxy);!predicate{return false}
            return true
        }
        // Evaluate result ++ SortedSet(x) before names ++ SortedSet(x.name).
        one,ok:=scopedSourceMemberProxySet([]MemberProxy{x})
        if !ok{return false}
        updated,ok:=scalasorted.Concat(res,one)
        if !ok{return false}
        nameOne,ok:=scopedSourceStringSet([]string{x.GetName()})
        if !ok{return false}
        updatedNames,ok:=scalasorted.Concat(names,nameOne)
        if !ok{return false}
        res,names=updated,updatedNames
        return true
    }){return zero,false}
    return res,true
}
