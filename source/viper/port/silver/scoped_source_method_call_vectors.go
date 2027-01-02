// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Selected Gobra CallEncoding.scala65–83 and Silver Statement.scala82.
// The direct source constructor consumes actual retained Writer vectors.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/sourcewritervec"
)

type scopedSourceMethodCallVectors struct{
    owner *MethodCall
    args sourcewritervec.SourceWriterEffectVector[Exp]
    targets sourcewritervec.SourceWriterEffectVector[*LocalVar]
}
func ScopedSourceMethodCallVectorsMarked(x *MethodCall)bool{return x!=nil&&x.sourceMethodCallVectors!=nil}
func ScopedSourceNewMethodCallVectors(name string,args sourcewritervec.SourceWriterEffectVector[Exp],targets sourcewritervec.SourceWriterEffectVector[*LocalVar],
    pos Position,info Info,errT ErrorTrafo)(*MethodCall,bool){
    if !sourcewritervec.SameCanonical(args,targets){return nil,false}
    for i:=0;i<args.Len();i++{if !scopedSourceGoCallFixedOwned(args.At(i)){return nil,false}}
    for i:=0;i<targets.Len();i++{v:=targets.At(i);if v==nil||v.Self()!=v{return nil,false}}
    x:=NewMethodCall(name,args.Values(),targets.Values(),pos,info,errT)
    x.sourceMethodCallVectors=&scopedSourceMethodCallVectors{x,args,targets}
    return x,true
}
func ScopedSourceMethodCallVectors(x *MethodCall)(sourcewritervec.SourceWriterEffectVector[Exp],sourcewritervec.SourceWriterEffectVector[*LocalVar],bool){
    var noArgs sourcewritervec.SourceWriterEffectVector[Exp]
    var noTargets sourcewritervec.SourceWriterEffectVector[*LocalVar]
    if x==nil||x.Self()!=x||x.sourceMethodCallVectors==nil||sourceMethodCallListMarked(x){return noArgs,noTargets,false}
    v:=x.sourceMethodCallVectors
    if v.owner!=x||!sourcewritervec.SameCanonical(v.args,v.targets)||v.args.Len()!=len(x.args)||v.targets.Len()!=len(x.targets){return noArgs,noTargets,false}
    for i,p:=range x.args{a:=v.args.At(i);if !scopedSourceGoCallFixedOwned(a)||a!=p{return noArgs,noTargets,false}}
    for i,p:=range x.targets{a:=v.targets.At(i);if a==nil||a.Self()!=a||a!=p{return noArgs,noTargets,false}}
    return v.args,v.targets,true
}
// Actual immutable Vector equality: reference first, then size then
// ordered first-list child equality. No native slice identity or
// broader source child equality inferred.
func scopedSourceMethodCallVectorEqual[A any](a,b sourcewritervec.SourceWriterEffectVector[A],equal func(A,A)(bool,bool))(bool,bool){
    same,known:=sourcewritervec.Same(a,b);if !known||same{return same,known}
    if a.Len()!=b.Len(){return false,true}
    for i:=0;i<a.Len();i++{same,known:=equal(a.At(i),b.At(i));if !known||!same{return same,known}}
    return true,true
}
func ScopedSourceMethodCallEqual(a,b *MethodCall,equal func(Exp,Exp)(bool,bool))(bool,bool){
    aArgs,aTargets,ak:=ScopedSourceMethodCallVectors(a)
    bArgs,bTargets,bk:=ScopedSourceMethodCallVectors(b)
    if !ak||!bk||equal==nil{return false,false}
    if a==b{return true,true}
    same,known:=SourceCauseStringEqual(a.methodName,b.methodName);if !known||!same{return same,known}
    same,known=scopedSourceMethodCallVectorEqual(aArgs,bArgs,equal);if !known||!same{return same,known}
    return scopedSourceMethodCallVectorEqual(aTargets,bTargets,func(x,y *LocalVar)(bool,bool){return equal(x,y)})
}

// Actual first-list lazy Children slots correspond to the source
// constructor's native projections, not reconstructed vector IDs.
func ScopedSourceMethodCallReadChildren(x *MethodCall)(string,sourcewritervec.SourceWriterEffectVector[Exp],sourcewritervec.SourceWriterEffectVector[*LocalVar],bool){
    args,targets,known:=ScopedSourceMethodCallVectors(x)
    if !known{return "",args,targets,false}
    children:=x.Children()
    if len(children)!=3{return "",args,targets,false}
    name,ok:=children[0].(string);if !ok||name!=x.methodName{return "",args,targets,false}
    a,ok:=children[1].([]Exp);if !ok||len(a)!=len(x.args)||reflect.ValueOf(a).Pointer()!=reflect.ValueOf(x.args).Pointer(){return "",args,targets,false}
    t,ok:=children[2].([]*LocalVar);if !ok||len(t)!=len(x.targets)||reflect.ValueOf(t).Pointer()!=reflect.ValueOf(x.targets).Pointer(){return "",args,targets,false}
    return name,args,targets,true
}
// withChildren repeats the real lazy product; demand scalar then
// args then targets only when preceding equality succeeds.
func ScopedSourceMethodCallChildrenEqual(x *MethodCall,name string,args sourcewritervec.SourceWriterEffectVector[Exp],targets sourcewritervec.SourceWriterEffectVector[*LocalVar],equal func(Exp,Exp)(bool,bool))(bool,bool){
    originalArgs,originalTargets,known:=ScopedSourceMethodCallVectors(x)
    if !known||equal==nil{return false,false}
    children:=x.Children()
    if len(children)!=3{return false,false}
    n,ok:=children[0].(string);if !ok{return false,false}
    same,known:=SourceCauseStringEqual(n,name);if !known||!same{return same,known}
    a,ok:=children[1].([]Exp);if !ok||len(a)!=len(x.args)||reflect.ValueOf(a).Pointer()!=reflect.ValueOf(x.args).Pointer(){return false,false}
    same,known=scopedSourceMethodCallVectorEqual(originalArgs,args,equal);if !known||!same{return same,known}
    t,ok:=children[2].([]*LocalVar);if !ok||len(t)!=len(x.targets)||reflect.ValueOf(t).Pointer()!=reflect.ValueOf(x.targets).Pointer(){return false,false}
    return scopedSourceMethodCallVectorEqual(originalTargets,targets,func(a,b *LocalVar)(bool,bool){return equal(a,b)})
}
// Original typed mirror lookup before separate metadata. Bind mapped
// source vectors to the actual new constructor result, not another call.
func ScopedSourceRebuildMethodCall(x *MethodCall,name string,args sourcewritervec.SourceWriterEffectVector[Exp],targets sourcewritervec.SourceWriterEffectVector[*LocalVar])(*MethodCall,bool){
    if _,_,known:=ScopedSourceMethodCallVectors(x);!known||!sourcewritervec.SameCanonical(args,targets){return nil,false}
    constructor:=RewritableObj.primaryConstructors(x)
    first:=[]any{name,args.Values(),targets.Values()}
    second:=x.GetMetadata()
    if len(second)!=3{return nil,false}
    pos,pok:=second[0].(Position);info,iok:=second[1].(Info);trafo,tok:=second[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,v:=range []any{pos,info,trafo}{rv:=reflect.ValueOf(v);if rv.Kind()==reflect.Pointer&&rv.IsNil(){return nil,false}}
    result,ok:=constructor(append(first,second...)).(*MethodCall)
    if !ok||result==nil||result.Self()!=result{return nil,false}
    result.sourceMethodCallVectors=&scopedSourceMethodCallVectors{result,args,targets}
    _,_,known:=ScopedSourceMethodCallVectors(result)
    return result,known
}
