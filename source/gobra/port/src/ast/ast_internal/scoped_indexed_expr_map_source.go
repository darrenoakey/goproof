// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala825–828,1265–1274;
// Desugar.scala2470–2476,3260–3274; ArrayEncoding.scala187.
// Scala 2.13.18 immutable Map.scala and HashMap.scala.
package internal

import (
    "math/big"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// Source BigInt is immutable; these native key projections are value
// copies, never a retained source object or boxed occurrence witness.
// Each builder captures the exact input integer before retaining it.
type SourceIndexedExprBinding struct{
    Index *big.Int
    Value Expr
}
type SourceIndexedExprMap struct{
    value scalachamp.Map[*big.Int,Expr]
}

var sourceIndexedExprMapOps=func()*scalachamp.MapOps[*big.Int,Expr]{
    keys,ok:=scalachamp.NewOps(
        util.ScalaBigIntValueHash,
        func(a,b *big.Int)(bool,bool){
            if a==nil||b==nil{return false,false}
            return a.Cmp(b)==0,true
        },
        // Source BigInt object identity is not available in the value
        // projection; no admitted builder operation demands it.
        func(a,b *big.Int)(bool,bool){return false,false},
    )
    if !ok{panic("invalid source indexed expression BigInt key domain")}
    ops,ok:=scalachamp.NewMapOps(keys,
        func(a,b Expr)(bool,bool){return false,false},
    )
    if !ok{panic("invalid source indexed expression Map domain")}
    return ops
}()

// Source Vector[(BigInt,Expr)].toMap: exact encounter order, fifth
// distinct key promotes to CHAMP, true Scala BigInt hash collisions
// retained by existing source builder law, last duplicate value wins.
func SourceIndexedExprMapFromBindings(bindings []SourceIndexedExprBinding)(SourceIndexedExprMap,bool){
    builder,ok:=scalachamp.NewMapBuilder(sourceIndexedExprMapOps,scalachamp.SmallMapFactory)
    if !ok{return SourceIndexedExprMap{},false}
    for _,p:=range bindings{
        if p.Index==nil{return SourceIndexedExprMap{},false}
        if !builder.Add(new(big.Int).Set(p.Index),p.Value){return SourceIndexedExprMap{},false}
    }
    return SourceIndexedExprMap{builder.Result()},true
}
func (m SourceIndexedExprMap) Valid()bool{return m.value.Valid()}
func (m SourceIndexedExprMap) Len()int{return m.value.Len()}
func (m SourceIndexedExprMap) Get(i *big.Int)(Expr,bool,bool){
    if i==nil{return nil,false,false}
    return m.value.Get(i)
}
func (m SourceIndexedExprMap) Contains(i *big.Int)(bool,bool){
    if i==nil{return false,false}
    return m.value.Contains(i)
}

// Source iterator encounter sequence, not sorting or native map
// iteration. No caller receives an alias to private BigInt key state.
func (m SourceIndexedExprMap) Entries()([]SourceIndexedExprBinding,bool){
    if !m.Valid(){return nil,false}
    out:=make([]SourceIndexedExprBinding,0,m.Len())
    if !m.value.Each(func(p scalachamp.MapEntry[*big.Int,Expr])bool{
        out=append(out,SourceIndexedExprBinding{new(big.Int).Set(p.Key),p.Value});return true
    }){return nil,false}
    return out,true
}

// Actual source key-preserving Map.map family. Builder retains its
// private immutable key representative; callback receives only value
// projection. Exact source factory and iterator order, no eager hash
// before compact promotion, no source Map occurrence claim.
func (m SourceIndexedExprMap) MapValues(f func(*big.Int,Expr)(Expr,bool))(SourceIndexedExprMap,bool){
    if !m.Valid()||f==nil{return SourceIndexedExprMap{},false}
    builder,ok:=scalachamp.NewMapBuilder(sourceIndexedExprMapOps,m.value.Factory())
    if !ok{return SourceIndexedExprMap{},false}
    if !m.value.Each(func(p scalachamp.MapEntry[*big.Int,Expr])bool{
        v,known:=f(new(big.Int).Set(p.Key),p.Value)
        return known&&builder.Add(p.Key,v)
    }){return SourceIndexedExprMap{},false}
    return SourceIndexedExprMap{builder.Result()},true
}

// Exact source value laws for admitted nested expression products.
func ScopedSourceIndexedExprMapEqual(a,b SourceIndexedExprMap)(bool,bool){
    return scalachamp.BigIntMapValueEqual(a.value,b.value,ScopedCGExprEqual)
}
func ScopedSourceIndexedExprMapHash(m SourceIndexedExprMap)(uint32,bool){
    if !m.Valid(){return 0,false}
    hashes:=make([]uint32,0,m.Len())
    if !scalachamp.BigIntMapEachForHash(m.value,func(keyHash uint32,v Expr)bool{
        h,ok:=ScopedCGExprHash(v);if !ok{return false}
        tuple,ok:=util.ScalaCaseClassValueHash("Tuple2",keyHash,h)
        if !ok{return false}
        hashes=append(hashes,tuple);return true
    }){return 0,false}
    return util.ScalaMapValueHash(hashes),true
}

func NewSourceIndexedExprMap(bindings []SourceIndexedExprBinding)SourceIndexedExprMap{
    m,ok:=SourceIndexedExprMapFromBindings(bindings)
    if !ok{panic("source indexed expression Map construction unavailable")}
    return m
}
func (m SourceIndexedExprMap) SourceEntries()[]SourceIndexedExprBinding{
    entries,ok:=m.Entries()
    if !ok{panic("source indexed expression Map iteration unavailable")}
    return entries
}
// Actual SequenceLit require traverses its source Map in order and
// stops at the first failed bounds predicate, before eager typ creation.
func (m SourceIndexedExprMap) allWithinBounds(length *big.Int)bool{
    if !m.Valid(){panic("source indexed expression Map unavailable")}
    return m.value.Each(func(p scalachamp.MapEntry[*big.Int,Expr])bool{
        return p.Key.Sign()>=0&&p.Key.Cmp(length)<0
    })
}

// Selected SequenceLit source maxBy(_._1)._1 after actual nonempty
// guard. The source fold measures each actual source map entry once,
// replaces only on strictly greater BigInt value, retains first max.
// Returned value is defensive numeric projection, not BigInt identity.
func(m SourceIndexedExprMap)SourceMaxIndexValue()*big.Int{
    if !m.Valid()||m.Len()==0{panic("source indexed expression maxBy unavailable")}
    var maxElem *SourceIndexedExprBinding
    var maxF *big.Int
    if !m.value.Each(func(e scalachamp.MapEntry[*big.Int,Expr])bool{
        pair:=&SourceIndexedExprBinding{Index:e.Key,Value:e.Value}
        measure:=pair.Index
        if maxElem==nil||measure.Cmp(maxF)>0{maxElem=pair;maxF=measure}
        return true
    })||maxElem==nil{panic("source indexed expression maxBy unavailable")}
    return new(big.Int).Set(maxElem.Index)
}
