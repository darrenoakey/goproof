// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Strategy.scala selected ContextVisitor TopDown same-node rule;
// actual singleton Map.map tuple child0 then child1, independent
// mapped binding and repeated Rewritable.withChildren comparison.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
func sourcePermissionMap1Rewrite(m *sourceDomainTypeMap1,rewrite func(Node)(Node,bool))(*sourceDomainTypeMap1,bool){
    if !sourceDomainTypeMap1Known(m)||rewrite==nil{return nil,false}
    // Original map iterator callback fresh (k,v), then recursive
    // Tuple2 mapping k followed by v and fresh output tuple.
    pair:=&sourceDomainTypeBinding{m.pair.key,m.pair.value}
    k,known:=rewrite(pair.key);if !known{return nil,false}
    key,ok:=k.(*TypeVar);if !ok||!sourceDomainTypeKeyKnown(key){return nil,false}
    v,known:=rewrite(pair.value);if !known{return nil,false}
    value,ok:=v.(Type);if !ok||!sourcePureFunctionNodeOwned(value){return nil,false}
    return sourceDomainTypeMap1Build(&sourceDomainTypeBinding{key,value})
}
func sourcePermissionMap1Equal(a,b *sourceDomainTypeMap1)(bool,bool){
    if !sourceDomainTypeMap1Known(a)||!sourceDomainTypeMap1Known(b){return false,false}
    if a==b{return true,true}
    p:=a.pair
    value,found,known:=b.value.Get(p.key)
    if !known||!found{return false,known}
    return SourceCauseTypeEqual(value,p.value,make(map[SourceCauseTypePair]bool))
}
func sourcePermissionMap1Slot(slot any,native rt.Map[*TypeVar,Type])bool{
    actual,ok:=slot.(rt.Map[*TypeVar,Type]);return ok&&actual==native
}
func sourcePermissionDomainTypeSame(x *DomainType,next func(Node)(Node,bool))bool{
    if !scopedSourceDomainTypeKnown(x){return false}
    o:=x.sourceDomainType
    c:=x.Children();if len(c)!=2{return false}
    name,ok:=c[0].(string);if !ok||name!=o.name||!sourcePermissionMap1Slot(c[1],x.partialTypVarsMap){return false}
    // Original first-list name scalar remains unchanged; actual map
    // recursive children follow (second-list params are not children).
    mapped,known:=sourcePermissionMap1Rewrite(o.partial,next);if !known{return false}
    children:=x.Children();if len(children)!=2{return false}
    current,ok:=children[0].(string);if !ok{return false}
    same,known:=SourceCauseStringEqual(current,name);if !known||!same{return false}
    if !sourcePermissionMap1Slot(children[1],x.partialTypVarsMap){return false}
    same,known=sourcePermissionMap1Equal(o.partial,mapped)
    return known&&same // selected unchanged ContextVisitor only
}
func sourcePermissionDomainAppList1Same(x *DomainFuncApp,next func(Node)(Node,bool),nextExp func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))bool{
    if !scopedSourceDomainAppList1Known(x){return false}
    o:=x.sourceDomainAppList1
    c:=x.Children();if len(c)!=3{return false}
    name,ok:=c[0].(string);if !ok||name!=o.name{return false}
    args,ok:=c[1].([]Exp);if !ok||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.args).Pointer()||!sourceProgramListMatches(o.args,args)||!sourcePermissionMap1Slot(c[2],x.typVarMap){return false}
    mappedArgs,known:=sourcewriterlist.MapQualified(o.args,nextExp);if !known{return false}
    mappedMap,known:=sourcePermissionMap1Rewrite(o.types.owner,next);if !known{return false}
    children:=x.Children();if len(children)!=3{return false}
    current,ok:=children[0].(string);if !ok{return false}
    same,known:=SourceCauseStringEqual(current,name);if !known||!same{return false}
    raw,ok:=children[1].([]Exp);if !ok||reflect.ValueOf(raw).Pointer()!=reflect.ValueOf(x.args).Pointer()||!sourceProgramListMatches(o.args,raw){return false}
    same,known=sourcewriterlist.Equal(o.args,mappedArgs,equal);if !known||!same{return false}
    if !sourcePermissionMap1Slot(children[2],x.typVarMap){return false}
    same,known=sourcePermissionMap1Equal(o.types.owner,mappedMap)
    return same&&known
}
func sourcePermissionDomainAppVec1Same(x *DomainFuncApp,next func(Node)(Node,bool),nextExp func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))bool{
    if !scopedSourceDomainAppVec1Known(x){return false}
    o:=x.sourceDomainAppVec1
    c:=x.Children();if len(c)!=3{return false}
    name,ok:=c[0].(string);if !ok||name!=o.name{return false}
    slot:=func(a any)bool{
        raw,ok:=a.([]Exp);if !ok||len(raw)!=o.args.Len()||reflect.ValueOf(raw).Pointer()!=reflect.ValueOf(x.args).Pointer(){return false}
        for i,e:=range raw{if e!=o.args.At(i){return false}}
        return true
    }
    if !slot(c[1])||!sourcePermissionMap1Slot(c[2],x.typVarMap){return false}
    mappedArgs,known:=sourcewritervec.Map(o.args,nextExp);if !known{return false}
    mappedMap,known:=sourcePermissionMap1Rewrite(o.types.owner,next);if !known{return false}
    children:=x.Children();if len(children)!=3{return false}
    current,ok:=children[0].(string);if !ok{return false}
    same,known:=SourceCauseStringEqual(current,name);if !known||!same||!slot(children[1]){return false}
    same,known=scopedSourceMethodCallVectorEqual(o.args,mappedArgs,equal);if !known||!same{return false}
    if !sourcePermissionMap1Slot(children[2],x.typVarMap){return false}
    same,known=sourcePermissionMap1Equal(o.types.owner,mappedMap)
    return same&&known
}
