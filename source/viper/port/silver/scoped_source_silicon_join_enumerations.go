// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/rt")
type ScopedSourceSiliconJoinEnumWitness struct{
    Module func(kind string)(first,known bool)
    EnumerationClass func()bool
    ValClass func()bool
}
type sourceDependencyEnumValue struct{outer *sourceDependencyEnumeration;id int32;name *string;raw *rt.EnumValue}
type sourceDependencyEnumeration struct{
    self *sourceDependencyEnumeration
    kind string;witness *ScopedSourceSiliconJoinEnumWitness
    vmap *scalachamp.SourceMutableLookupMap[int32,*sourceDependencyEnumValue]
    vset any;vsetDefined bool
    nmap *scalachamp.SourceMutableLookupMap[int32,string]
    nextId int32;nextName any;topId,bottomId int32
    values [2]*sourceDependencyEnumValue
}
func sourceDependencyEnumKnown(m *sourceDependencyEnumeration)bool{
    if m==nil||m.self!=m||m.witness==nil||m.vmap==nil||m.nmap==nil||m.nextId!=2||m.topId!=2||m.bottomId!=0||m.vsetDefined||m.vset!=nil||m.nextName!=nil{return false}
    var raw [2]*rt.EnumValue
    switch m.kind{case "JoinType":if JoinType.sourceDependencyEnum!=m{return false};raw=[2]*rt.EnumValue{JoinType.source,JoinType.sink};case "EdgeType":if EdgeType.sourceDependencyEnum!=m{return false};raw=[2]*rt.EnumValue{EdgeType.up,EdgeType.down};default:return false}
    for i,v:=range m.values{if v==nil||v.outer!=m||v.id!=int32(i)||v.name!=nil||v.raw!=raw[i]||v.raw==nil{return false}}
    return true
}
func sourceDependencyEnumAccess(kind string,w *ScopedSourceSiliconJoinEnumWitness)(*sourceDependencyEnumeration,bool){
    if w==nil||w.Module==nil||w.EnumerationClass==nil||w.ValClass==nil{return nil,false}
    first,k:=w.Module(kind);if !k{return nil,false}
    var prior *sourceDependencyEnumeration;var native bool;var raw [2]*rt.EnumValue
    switch kind{case "JoinType":prior=JoinType.sourceDependencyEnum;native=JoinType.sourceDependencyNativeAccessed;raw=[2]*rt.EnumValue{JoinType.source,JoinType.sink};case "EdgeType":prior=EdgeType.sourceDependencyEnum;native=EdgeType.sourceDependencyNativeAccessed;raw=[2]*rt.EnumValue{EdgeType.up,EdgeType.down};default:return nil,false}
    if !first{return prior,sourceDependencyEnumKnown(prior)&&prior.witness==w}
    if prior!=nil||native||!w.EnumerationClass(){return nil,false}
    keys,k:=scalachamp.NewOps(func(a int32)(uint32,bool){return uint32(a),true},func(a,b int32)(bool,bool){return a==b,true},func(a,b int32)(bool,bool){return a==b,true});if !k{return nil,false}
    m:=&sourceDependencyEnumeration{kind:kind,witness:w};m.self=m
    // Original Enumeration(0) eager vmap, cache state, nmap and ids.
    m.vmap,k=scalachamp.NewSourceMutableLookupMap[int32,*sourceDependencyEnumValue](keys);if !k{return nil,false};m.vset=nil;m.vsetDefined=false
    m.nmap,k=scalachamp.NewSourceMutableLookupMap[int32,string](keys);if !k{return nil,false};m.nextId=0;m.nextName=nil;m.topId=0;m.bottomId=0
    // Source and Sink, or Up and Down: original noarg Value evaluates nextId,
    // then nextNameOrNull, then actual fresh Val and outer/value updates.
    for i:=0;i<2;i++{
        id:=m.nextId;var name *string
        if !w.ValClass(){return nil,false}
        v:=&sourceDependencyEnumValue{outer:m,id:id,name:name,raw:raw[i]}
        found,k:=m.vmap.Contains(id);if !k||found{return nil,false}
        if !m.vmap.AddOne(id,v){return nil,false};m.vsetDefined=false;m.nextId=id+1;if m.nextId>m.topId{m.topId=m.nextId};if id<m.bottomId{m.bottomId=id}
        m.values[i]=v
    }
    if kind=="JoinType"{JoinType.sourceDependencyEnum=m}else{EdgeType.sourceDependencyEnum=m}
    return m,sourceDependencyEnumKnown(m)
}
func sourceDependencyEnumSecond(kind string,w *ScopedSourceSiliconJoinEnumWitness)(*sourceDependencyEnumValue,bool){
    m,k:=sourceDependencyEnumAccess(kind,w);if !k{return nil,false};return m.values[1],true
}

func(x *JoinTypeT)requireOrdinaryDependencyEnum(){
    if x.sourceDependencyEnum!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source dependency Enumeration native entry held"})};x.sourceDependencyNativeAccessed=true
}
func(x *JoinTypeT)NewValue(name string)*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.NewValue(name)}
func(x *JoinTypeT)NewValueId(id int,name string)*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.NewValueId(id,name)}
func(x *JoinTypeT)Values()[]*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.Values()}
func(x *JoinTypeT)WithName(name string)*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.WithName(name)}

func(x *EdgeTypeT)requireOrdinaryDependencyEnum(){
    if x.sourceDependencyEnum!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source dependency Enumeration native entry held"})};x.sourceDependencyNativeAccessed=true
}
func(x *EdgeTypeT)NewValue(name string)*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.NewValue(name)}
func(x *EdgeTypeT)NewValueId(id int,name string)*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.NewValueId(id,name)}
func(x *EdgeTypeT)Values()[]*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.Values()}
func(x *EdgeTypeT)WithName(name string)*rt.EnumValue{x.requireOrdinaryDependencyEnum();return x.Enumeration.WithName(name)}
