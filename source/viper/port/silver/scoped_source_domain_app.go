// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Gobra DomainEncoding.scala88–99 and Silver Expression.scala410:
// concrete args source Vector and actual immutable Map.empty site.
package silver

import(
    "reflect"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
)

// The selected immutable.Map.empty occurrence is the canonical
// EmptyMap object (Scala immutable/Map.scala208,239). Its private
// token admits only this selected empty source factory, not an arbitrary
// native empty projection or generic Map backing implementation.
type scopedSourceDomainMap0Cell struct{_ byte}
var scopedSourceDomainMap0=&scopedSourceDomainMap0Cell{}
type ScopedSourceDomainTypeMap0 struct{
    source *scopedSourceDomainMap0Cell
    native rt.Map[*TypeVar,Type]
}
func ScopedSourceDomainEmptyTypeMap()ScopedSourceDomainTypeMap0{
    return ScopedSourceDomainTypeMap0{source:scopedSourceDomainMap0,native:rt.EmptyMap[*TypeVar,Type]()}
}
func(m ScopedSourceDomainTypeMap0)known()bool{
    return m.source==scopedSourceDomainMap0&&m.native.Len()==0
}
type scopedSourceDomainAppOwner struct{
    self *DomainFuncApp
    args ScopedSourceFuncAppVector
    types ScopedSourceDomainTypeMap0
    checkResult sourceFunctionErrors
}
func ScopedSourceDomainAppMarked(x *DomainFuncApp)bool{return x!=nil&&(x.sourceDomainApp!=nil||x.sourceDomainAppList1!=nil||x.sourceDomainAppVec1!=nil||x.sourceDomainAppMapN!=nil||x.sourceTerminationListMapApp!=nil)}
func ScopedSourceNewDomainApp(name string,args ScopedSourceFuncAppVector,types ScopedSourceDomainTypeMap0,pos Position,info Info,typ Type,domain string,errT ErrorTrafo)(*DomainFuncApp,bool){
    if !args.known()||!args.lowerMarked||!types.known(){return nil,false}
    x:=NewDomainFuncApp(name,append([]Exp(nil),args.values...),types.native,pos,info,typ,domain,errT)
    x.sourceDomainApp=&scopedSourceDomainAppOwner{self:x,args:args,types:types}
    return x,true
}
func ScopedSourceDomainAppFields(x *DomainFuncApp)(ScopedSourceFuncAppVector,ScopedSourceDomainTypeMap0,bool){
    var noArgs ScopedSourceFuncAppVector
    var noMap ScopedSourceDomainTypeMap0
    if !scopedSourceGoCallFixedOwned(x)||x.sourceDomainApp==nil||x.sourceDomainAppList1!=nil||x.sourceDomainAppVec1!=nil||x.sourceDomainAppMapN!=nil{return noArgs,noMap,false}
    owner:=x.sourceDomainApp
    if owner.self!=x||!owner.args.known()||!owner.args.lowerMarked||!owner.types.known()||x.typVarMap.Len()!=0||len(x.args)!=len(owner.args.values){return noArgs,noMap,false}
    for i,e:=range x.args{if !scopedSourceGoCallFixedOwned(e)||e!=owner.args.values[i]{return noArgs,noMap,false}}
    return owner.args,owner.types,true
}

// Original DomainFuncApp first-list name, args Seq, typVarMap Map.
// Runtime type, domainName and metadata belong to the second list.
func ScopedSourceDomainAppHash(x *DomainFuncApp,hash func(Exp)(uint32,bool))(uint32,bool){
    if scopedSourceDomainAppMapNMarked(x){return sourceDomainAppMapNHash(x,hash)}
    if scopedSourceDomainAppVec1Marked(x){return sourceDomainAppVec1Hash(x,hash)}
    if scopedSourceDomainAppList1Marked(x){return sourceDomainAppList1Hash(x,hash)}
    if !scopedSourceGoCallFixedOwned(x)||hash==nil{return 0,false}
    name,known:=scalavalue.ScalaUTF16StringHash(x.Funcname());if !known{return 0,false}
    args,types,known:=ScopedSourceDomainAppFields(x);if !known{return 0,false}
    h,known:=args.Hash(hash);if !known{return 0,false}
    if !types.known(){return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DomainFuncApp",name,h,scalavalue.ScalaMapValueHash(nil))
}
func ScopedSourceDomainAppEqual(a,b *DomainFuncApp,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if scopedSourceDomainAppMapNMarked(a)||scopedSourceDomainAppMapNMarked(b){return sourceDomainAppMapNEqual(a,b,equal)}
    if scopedSourceDomainAppVec1Marked(a)||scopedSourceDomainAppVec1Marked(b){return sourceDomainAppVec1Equal(a,b,equal)}
    if scopedSourceDomainAppList1Marked(a)||scopedSourceDomainAppList1Marked(b){return sourceDomainAppList1Equal(a,b,equal)}
    av,am,ak:=ScopedSourceDomainAppFields(a)
    bv,bm,bk:=ScopedSourceDomainAppFields(b)
    if !ak||!bk{return false,false}
    if a==b{return true,true}
    same,known:=SourceCauseStringEqual(a.Funcname(),b.Funcname());if !known||!same{return same,known}
    same,known=av.Equal(bv,equal);if !known||!same{return same,known}
    // Actual Map.equals canonical EmptyMap reference identity after
    // the prior name and argument product fields have compared equal.
    return am.source==bm.source,true
}

// Actual immutable MapOps.keys creates a fresh ImmutableKeySet,
// values creates a fresh AbstractIterable. Each observes EmptyMap
// knownSize==0, so the direct Vector ++ retains its source occurrence.
type scopedSourceDomainEmptyKeys struct{owner *scopedSourceDomainMap0Cell}
type scopedSourceDomainEmptyValues struct{owner *scopedSourceDomainMap0Cell}
func(m ScopedSourceDomainTypeMap0)keys()*scopedSourceDomainEmptyKeys{return &scopedSourceDomainEmptyKeys{m.source}}
func(m ScopedSourceDomainTypeMap0)values()*scopedSourceDomainEmptyValues{return &scopedSourceDomainEmptyValues{m.source}}
func(v *scopedSourceDomainEmptyKeys)knownSize()(int,bool){return 0,v!=nil&&v.owner==scopedSourceDomainMap0}
func(v *scopedSourceDomainEmptyValues)knownSize()(int,bool){return 0,v!=nil&&v.owner==scopedSourceDomainMap0}
func ScopedSourceDomainAppSubnodes(x *DomainFuncApp)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    args,m,known:=ScopedSourceDomainAppFields(x);if !known{return no,false}
    nodes,known:=sourcewritervec.CovariantView[Exp,Node](args.lower);if !known{return no,false}
    keys:=m.keys()
    if size,known:=keys.knownSize();!known||size!=0{return no,false}
    nodes,known=sourcewritervec.AppendIterableResult(nodes,[]Node(nil));if !known{return no,false}
    values:=m.values()
    if size,known:=values.knownSize();!known||size!=0{return no,false}
    nodes,known=sourcewritervec.AppendIterableResult(nodes,[]Node(nil));if !known{return no,false}
    // Actual outer Typed case appends Seq(t.typ), a singleton List.
    typ:=x.Typ()
    if !sourcePureFunctionNodeOwned(typ){return no,false}
    list:=sourceTriggerListCons[Node](typ,nil)
    return sourcewritervec.AppendIterableResult(nodes,sourceTriggerListValues(list))
}

// Actual retained first-list product slots; native correspondence is
// only an owner check, not inferred source Seq/Map identity.
func scopedSourceDomainAppArgsSlot(x *DomainFuncApp,slot any)(ScopedSourceFuncAppVector,bool){
    raw,ok:=slot.([]Exp)
    if !ok||len(raw)!=len(x.args)||reflect.ValueOf(raw).Pointer()!=reflect.ValueOf(x.args).Pointer(){return ScopedSourceFuncAppVector{},false}
    args,_,known:=ScopedSourceDomainAppFields(x)
    return args,known
}
func scopedSourceDomainAppMapSlot(x *DomainFuncApp,slot any)(ScopedSourceDomainTypeMap0,bool){
    raw,ok:=slot.(rt.Map[*TypeVar,Type])
    if !ok||raw!=x.typVarMap{return ScopedSourceDomainTypeMap0{},false}
    _,m,known:=ScopedSourceDomainAppFields(x)
    return m,known
}
func ScopedSourceDomainAppReadChildren(x *DomainFuncApp)(string,ScopedSourceFuncAppVector,ScopedSourceDomainTypeMap0,bool){
    var noArgs ScopedSourceFuncAppVector
    var noMap ScopedSourceDomainTypeMap0
    if _,_,known:=ScopedSourceDomainAppFields(x);!known{return "",noArgs,noMap,false}
    fields:=x.Children()
    if len(fields)!=3{return "",noArgs,noMap,false}
    name,ok:=fields[0].(string)
    if !ok||name!=x.funcname{return "",noArgs,noMap,false}
    args,known:=scopedSourceDomainAppArgsSlot(x,fields[1]);if !known{return "",noArgs,noMap,false}
    types,known:=scopedSourceDomainAppMapSlot(x,fields[2]);if !known{return "",noArgs,noMap,false}
    return name,args,types,true
}
func ScopedSourceDomainAppChildrenEqual(x *DomainFuncApp,name string,args ScopedSourceFuncAppVector,types ScopedSourceDomainTypeMap0,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if _,_,known:=ScopedSourceDomainAppFields(x);!known{return false,false}
    fields:=x.Children()
    if len(fields)!=3{return false,false}
    oldName,ok:=fields[0].(string);if !ok{return false,false}
    same,known:=SourceCauseStringEqual(oldName,name);if !known||!same{return same,known}
    original,known:=scopedSourceDomainAppArgsSlot(x,fields[1]);if !known{return false,false}
    same,known=original.Equal(args,equal);if !known||!same{return same,known}
    // Actual third field compared only after the mapped argument Vec
    // equals original. EmptyMap maps no entries and keeps singleton.
    oldTypes,known:=scopedSourceDomainAppMapSlot(x,fields[2]);if !known||!types.known(){return false,false}
    return oldTypes.source==types.source,true
}
func scopedSourceDomainAppMirrorResult(constructor func([]any)any,first,second []any,args ScopedSourceFuncAppVector,types ScopedSourceDomainTypeMap0)(*DomainFuncApp,bool){
    if constructor==nil||!args.known()||!args.lowerMarked||!types.known()||len(first)!=3||len(second)!=5{return nil,false}
    for _,i:=range []int{0,1,2,4}{
        value:=second[i];if value==nil{return nil,false}
        v:=reflect.ValueOf(value);if v.Kind()==reflect.Pointer&&v.IsNil(){return nil,false}
    }
    if _,ok:=second[3].(string);!ok{return nil,false}
    result,ok:=constructor(rt.Concat(first,second)).(*DomainFuncApp)
    if !ok||!scopedSourceGoCallFixedOwned(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    result.sourceDomainApp=&scopedSourceDomainAppOwner{self:result,args:args,types:types}
    _,_,known:=ScopedSourceDomainAppFields(result)
    return result,known
}
// Actual selected changed source constructor mirror lookup before
// second-list metadata fields. The mapped lower Vec and actual Map0
// are bound to that new concrete constructor result only.
func ScopedSourceRebuildDomainApp(x *DomainFuncApp,name string,args ScopedSourceFuncAppVector,types ScopedSourceDomainTypeMap0)(*DomainFuncApp,bool){
    if _,_,known:=ScopedSourceDomainAppFields(x);!known{return nil,false}
    constructor:=RewritableObj.primaryConstructors(x)
    first:=[]any{name,append([]Exp(nil),args.values...),types.native}
    second:=[]any{x.Pos(),x.Info(),x.Typ(),x.DomainName(),x.ErrT()}
    return scopedSourceDomainAppMirrorResult(constructor,first,second,args,types)
}
// Only the actual metadata-only WithMeta route carries unchanged
// source first-list fields; arbitrary native WithChildren does not.
func scopedSourceDomainAppWithMeta(x *DomainFuncApp,constructor func([]any)any,second []any)(*DomainFuncApp,bool){
    name,args,types,known:=ScopedSourceDomainAppReadChildren(x)
    if !known{return nil,false}
    first:=[]any{name,append([]Exp(nil),args.values...),types.native}
    return scopedSourceDomainAppMirrorResult(constructor,first,second,args,types)
}

// Actual Strategy Map.map on the canonical immutable EmptyMap has
// no entry/Tuple2/key/value callbacks. Its empty builder returns the
// actual same immutable Map.empty singleton.
func(m ScopedSourceDomainTypeMap0)MapEmpty()(ScopedSourceDomainTypeMap0,bool){
    if !m.known(){return ScopedSourceDomainTypeMap0{},false}
    return ScopedSourceDomainEmptyTypeMap(),true
}
