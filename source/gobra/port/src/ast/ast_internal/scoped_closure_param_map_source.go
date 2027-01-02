// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:1227–1230, Desugar.scala:301–304,
// Core.scala:68–70, ClosureSpecsEncoder.scala:269.
// Scala 2.13.18 immutable Map.scala and HashMap.scala.
// Dormant exact source Map[Int, Expr] construction/projection domain.

package internal

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// Source Int is signed 32 bits. The binding projection is not the
// source Tuple2 occurrence reference or a native unordered Go map.
type SourceClosureParamBinding struct {
    Index int32
    Value Expr
}

type SourceClosureParamMap struct {
    value scalachamp.Map[int32,Expr]
}

var sourceClosureParamMapOps=func()*scalachamp.MapOps[int32,Expr]{
    keys,ok:=scalachamp.NewOps(
        func(k int32)(uint32,bool){return uint32(k),true},
        func(a,b int32)(bool,bool){return a==b,true},
        // Boxed Int reference identity is not retained. None of the
        // admitted operations below calls immutable Updated.
        func(a,b int32)(bool,bool){return false,false},
    )
    if !ok{panic("invalid source ClosureSpec parameter key domain")}
    ops,ok:=scalachamp.NewMapOps(keys,
        // Actual builder paths do not ask value reference identity.
        // Never invent it for a future immutable update operation.
        func(a,b Expr)(bool,bool){return false,false},
    )
    if !ok{panic("invalid source ClosureSpec parameter Map domain")}
    return ops
}()

// Vector[(Int,Expr)].toMap: original encounter order, compact Map1–4
// until fifth distinct key, then the immutable CHAMP builder. Last
// duplicate value wins; no insertion-order claim for promoted Map.
func SourceClosureParamMapFromBindings(bindings []SourceClosureParamBinding)(SourceClosureParamMap,bool){
    builder,ok:=scalachamp.NewMapBuilder(sourceClosureParamMapOps,scalachamp.SmallMapFactory)
    if !ok{return SourceClosureParamMap{},false}
    for _,p:=range bindings{
        if !builder.Add(p.Index,p.Value){return SourceClosureParamMap{},false}
    }
    return SourceClosureParamMap{builder.Result()},true
}

func (m SourceClosureParamMap) Valid()bool{return m.value.Valid()}
func (m SourceClosureParamMap) Len()int{return m.value.Len()}
func (m SourceClosureParamMap) Get(i int32)(Expr,bool,bool){return m.value.Get(i)}
func (m SourceClosureParamMap) Contains(i int32)(bool,bool){return m.value.Contains(i)}

// Source Map iterator encounter order, not a sorted projection. Each
// returned native record is a value-only projection of its binding.
func (m SourceClosureParamMap) Entries()([]SourceClosureParamBinding,bool){
    if !m.Valid(){return nil,false}
    out:=make([]SourceClosureParamBinding,0,m.Len())
    if !m.value.Each(func(p scalachamp.MapEntry[int32,Expr])bool{
        out=append(out,SourceClosureParamBinding{p.Key,p.Value});return true
    }){return nil,false}
    return out,true
}

// Source spec.params.map { case (i,_) => i -> f.args(i-1) }.
// Key sequence is unchanged but each result binding is newly computed.
// Compact source uses Map factory; promoted source uses HashMap factory.
// No callback is evaluated before its own source iterator encounter.
func (m SourceClosureParamMap) MapValues(f func(int32,Expr)(Expr,bool))(SourceClosureParamMap,bool){
    if !m.Valid()||f==nil{return SourceClosureParamMap{},false}
    builder,ok:=scalachamp.NewMapBuilder(sourceClosureParamMapOps,m.value.Factory())
    if !ok{return SourceClosureParamMap{},false}
    if !m.value.Each(func(p scalachamp.MapEntry[int32,Expr])bool{
        v,known:=f(p.Key,p.Value)
        return known&&builder.Add(p.Key,v)
    }){return SourceClosureParamMap{},false}
    return SourceClosureParamMap{builder.Result()},true
}

// Source Map structural equality for admitted internal Expr products.
// No ordinary reflective equality or missing source expression fallback.
func ScopedSourceClosureParamMapEqual(a,b SourceClosureParamMap)(bool,bool){
    return scalachamp.Int32MapValueEqual(a.value,b.value,ScopedCGExprEqual)
}

func ScopedSourceClosureParamMapHash(m SourceClosureParamMap)(uint32,bool){
    if !m.Valid(){return 0,false}
    hashes:=make([]uint32,0,m.Len())
    if !scalachamp.Int32MapEachForHash(m.value,func(k int32,v Expr)bool{
        h,ok:=ScopedCGExprHash(v);if !ok{return false}
        tuple,ok:=util.ScalaCaseClassValueHash("Tuple2",uint32(k),h)
        if !ok{return false}
        hashes=append(hashes,tuple);return true
    }){return 0,false}
    return util.ScalaMapValueHash(hashes),true
}

// The actual producer boundaries carry Scala Int indices from Vector
// zipWithIndex. A native int outside that range is no source Int witness.
func SourceClosureParamIndex(i int)int32{
    v:=int32(i)
    if int(v)!=i{panic("ClosureSpec parameter index has no source Int representation")}
    return v
}
func NewSourceClosureParamMap(bindings []SourceClosureParamBinding)SourceClosureParamMap{
    m,ok:=SourceClosureParamMapFromBindings(bindings)
    if !ok{panic("source ClosureSpec parameter Map construction unavailable")}
    return m
}
func (m SourceClosureParamMap) SourceEntries()[]SourceClosureParamBinding{
    entries,ok:=m.Entries()
    if !ok{panic("source ClosureSpec parameter Map iteration unavailable")}
    return entries
}
func (m SourceClosureParamMap) GetAt(i int)(Expr,bool){
    value,found,known:=m.Get(SourceClosureParamIndex(i))
    if !known{panic("source ClosureSpec parameter Map lookup unavailable")}
    return value,found
}
