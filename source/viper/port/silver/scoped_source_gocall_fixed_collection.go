// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver Expression.scala800–1191 and Rewritable.scala40–94.
// Actual selected fixed first-list Exp fields of range/sequence/set/map
// operations; the closed lookup product fields are shared with Trigger.
// Not arbitrary collection-bearing AST products or broader Trigger roots.
package silver

import "reflect"

func scopedSourceGoCallFixedOwned(x Exp)bool{
    v:=reflect.ValueOf(x)
    if !v.IsValid()||v.Kind()!=reflect.Pointer||v.IsNil(){return false}
    o,ok:=x.(interface{Self()any});if !ok{return false}
    w:=reflect.ValueOf(o.Self())
    return w.IsValid()&&w.Type()==v.Type()&&!w.IsNil()&&w.Pointer()==v.Pointer()
}

// Exact original concrete class and ordered, deferred first-list getters.
// Binding method values makes no field demand. Hash/equality may evaluate
// each original getter only when the actual child operation requires it;
// no Rewritable.children, Typ, metadata or later-child eager access.
func ScopedSourceGoCallFixedCollectionGetters(e Exp)(string,[]func() Exp,bool){
    if !scopedSourceGoCallFixedOwned(e){return "",nil,false}
    switch x:=e.(type){
    case *RangeSeq:return "RangeSeq",[]func() Exp{x.Low,x.High},true
    case *SeqAppend:return "SeqAppend",[]func() Exp{x.Left,x.Right},true
    case *SeqTake:return "SeqTake",[]func() Exp{x.S,x.N},true
    case *SeqDrop:return "SeqDrop",[]func() Exp{x.S,x.N},true
    case *SeqContains:return "SeqContains",[]func() Exp{x.Elem,x.S},true
    case *SeqUpdate:return "SeqUpdate",[]func() Exp{x.S,x.Idx,x.Elem},true
    case *AnySetUnion:return "AnySetUnion",[]func() Exp{x.Left,x.Right},true
    case *AnySetIntersection:return "AnySetIntersection",[]func() Exp{x.Left,x.Right},true
    case *AnySetSubset:return "AnySetSubset",[]func() Exp{x.Left,x.Right},true
    case *AnySetMinus:return "AnySetMinus",[]func() Exp{x.Left,x.Right},true
    case *AnySetContains:return "AnySetContains",[]func() Exp{x.Elem,x.S},true
    case *AnySetCardinality:return "AnySetCardinality",[]func() Exp{x.S},true
    case *Maplet:return "Maplet",[]func() Exp{x.Key,x.Value},true
    case *MapUpdate:return "MapUpdate",[]func() Exp{x.Base,x.Key,x.Value},true
    case *MapCardinality:return "MapCardinality",[]func() Exp{x.Base},true
    case *MapDomain:return "MapDomain",[]func() Exp{x.Base},true
    case *MapRange:return "MapRange",[]func() Exp{x.Base},true
    default:return sourceFixedLookupGetters(e)
    }
}

// GoCall's own admitted class domain, sharing fixed case-product bodies
// without invoking Trigger's narrower recursive root admission.
func ScopedSourceGoCallFixedCollectionHash(e Exp,hash func(Exp)(uint32,bool))(uint32,bool){
    return sourceFixedExpProductHash(e,ScopedSourceGoCallFixedCollectionGetters,hash)
}
func ScopedSourceGoCallFixedCollectionEqual(a,b Exp,equal func(Exp,Exp)(bool,bool))(bool,bool){
    return sourceFixedExpProductEqual(a,b,ScopedSourceGoCallFixedCollectionGetters,equal)
}

// Explicit pure complete projection for closed domain admission only.
// Actual hash/equality use the deferred getters directly.
func ScopedSourceGoCallFixedCollectionFields(e Exp)(string,[]Exp,bool){
    tag,getters,known:=ScopedSourceGoCallFixedCollectionGetters(e)
    if !known{return "",nil,false}
    fields:=make([]Exp,len(getters))
    for i,get:=range getters{fields[i]=get()}
    return tag,fields,true
}

// Actual source lazy children are read once on the unmatched path.
// Verify their concrete owner and equality of reference occurrence against
// the explicit original product getters; never infer structural inequality.
func ScopedSourceGoCallFixedCollectionReadChildren(e Exp)([]Exp,bool){
    _,getters,known:=ScopedSourceGoCallFixedCollectionGetters(e)
    if !known{return nil,false}
    retained:=e.Children()
    if len(retained)!=len(getters){return nil,false}
    children:=make([]Exp,len(retained))
    for i,v:=range retained{
        child,ok:=v.(Exp)
        if !ok||!scopedSourceGoCallFixedOwned(child)||child!=getters[i](){return nil,false}
        children[i]=child
    }
    return children,true
}

// Called only after complete source child mapping and known changed
// List equality. Actual selected constructor first-list then original
// Node metadata second-list. No forced copy, arbitrary reflection, or
// derived state copied outside the actual source HasExtraVars condition.
func ScopedSourceGoCallRebuildFixedCollection(e Exp,mapped []Exp)(Exp,bool){
    _,getters,known:=ScopedSourceGoCallFixedCollectionGetters(e)
    if !known||len(getters)!=len(mapped){return nil,false}
    constructor:=RewritableObj.primaryConstructors(e)
    first:=make([]any,len(mapped))
    for i,child:=range mapped{
        if !scopedSourceGoCallFixedOwned(child){return nil,false}
        first[i]=child
    }
    second:=e.GetMetadata()
    if len(second)!=3{return nil,false}
    pos,pok:=second[0].(Position)
    info,iok:=second[1].(Info)
    trafo,tok:=second[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,m:=range []any{pos,info,trafo}{
        p:=reflect.ValueOf(m)
        if p.Kind()==reflect.Pointer&&p.IsNil(){return nil,false}
    }
    result,ok:=constructor(append(first,second...)).(Exp)
    if !ok||!scopedSourceGoCallFixedOwned(result){return nil,false}
    if _,extra:=result.(HasExtraVars);extra{return nil,false}
    return result,true
}
