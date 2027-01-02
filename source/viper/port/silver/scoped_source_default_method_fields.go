// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Silver Method Program.scala404–438, original
// DefaultMethodEncoding final source constructor and eager scopes.
package silver

import(
    "reflect"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type ScopedSourceDefaultMethodFields struct{
    Args,Returns sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
    Pres,Posts sourcewritervec.SourceWriterEffectVector[Exp]
    Body sourceoption.Option[*Seqn]
}
type scopedSourceDefaultMethodOwner struct{
    self *Method
    name string
    fields ScopedSourceDefaultMethodFields
    scope sourcewritervec.SourceWriterEffectVector[Declaration]
    returnCheck sourcewriterlist.List[*ConsistencyError]
    checkResult sourceFunctionErrors
}
func scopedSourceDefaultMethodFieldsAdmitted(f ScopedSourceDefaultMethodFields)bool{
    if !sourcewritervec.SameCanonical(f.Args,f.Returns)||!sourcewritervec.SameCanonical(f.Args,f.Pres)||!sourcewritervec.SameCanonical(f.Args,f.Posts)||!f.Body.Known(){return false}
    for _,vs:=range []sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{f.Args,f.Returns}{
        for i:=0;i<vs.Len();i++{v:=vs.At(i);if v==nil||v.Self()!=v{return false}}
    }
    for _,vs:=range []sourcewritervec.SourceWriterEffectVector[Exp]{f.Pres,f.Posts}{
        for i:=0;i<vs.Len();i++{if !scopedSourceGoCallFixedOwned(vs.At(i)){return false}}
    }
    if f.Body.IsEmpty(){return true}
    root:=f.Body.Get()
    return scopedSourceDefaultMethodRootAdmitted(root)||scopedSourceOutlineGeneratedBodyAdmitted(root)
}
func scopedSourceDefaultMethodLabels(body sourceoption.Option[*Seqn])(sourcewriterlist.List[*Label],bool){
    if !body.Known(){return sourcewriterlist.List[*Label]{},false}
    if body.IsEmpty(){return sourcewriterlist.Nil[*Label](),true}
    return sourceMethodLabelsSource(body.Get())
}
func ScopedSourceNewDefaultMethod(name string,f ScopedSourceDefaultMethodFields,pos Position,info Info,errT ErrorTrafo)(*Method,bool){
    if !scopedSourceDefaultMethodFieldsAdmitted(f){return nil,false}
    body:=rt.None[*Seqn]()
    if f.Body.IsDefined(){body=rt.Some(f.Body.Get())}
    // Actual constructor first-list fields and source Self. Do not call
    // ordinary NewMethod: it would eagerly traverse labels natively
    // before the actual source scope operation, duplicating the demand.
    x:=&Method{name:name,formalArgs:f.Args.Values(),formalReturns:f.Returns.Values(),pres:f.Pres.Values(),posts:f.Posts.Values(),body:body}
    x.pos,x.info,x.errT=pos,info,errT
    x.InitSelf(x)
    args,known:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](f.Args);if !known{return nil,false}
    returns,known:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](f.Returns);if !known{return nil,false}
    declarations,known:=sourcewritervec.Concat(args,returns);if !known{return nil,false}
    // Actual val scopedDecls = formalArgs ++ formalReturns ++ labels:
    // first concat finishes BEFORE the def labels traverses body.
    labels,known:=scopedSourceDefaultMethodLabels(f.Body);if !known{return nil,false}
    declared,known:=sourcewriterlist.CovariantView[*Label,Declaration](labels);if !known{return nil,false}
    if declarations.Len()+declared.Len()>32{return nil,false}
    scope,known:=sourceDomainConcat(SourceDomainSeqVector(declarations),SourceDomainSeqList(declared));if !known||!scope.vector.Known(){return nil,false}
    declarations=scope.vector
    x.scopedDecls=declarations.Values()
    x.sourceDefaultMethod=&scopedSourceDefaultMethodOwner{self:x,name:name,fields:f,scope:declarations}
    _,known=ScopedSourceDefaultMethodFieldsOf(x)
    return x,known
}
func ScopedSourceDefaultMethodMarked(x *Method)bool{return x!=nil&&x.sourceDefaultMethod!=nil}
func ScopedSourceDefaultMethodFieldsOf(x *Method)(ScopedSourceDefaultMethodFields,bool){
    var no ScopedSourceDefaultMethodFields
    if x==nil||x.Self()!=x||x.sourceDefaultMethod==nil||x.sourceOutlineVectors!=nil||x.sourceLibraryMethod!=nil||x.sourceParsedMethod!=nil{return no,false}
    o:=x.sourceDefaultMethod;f:=o.fields
    if o.self!=x||o.name!=x.name||!scopedSourceDefaultMethodFieldsAdmitted(f)||!sourcewritervec.SameCanonical(f.Args,o.scope){return no,false}
    if len(x.formalArgs)!=f.Args.Len()||len(x.formalReturns)!=f.Returns.Len()||len(x.pres)!=f.Pres.Len()||len(x.posts)!=f.Posts.Len()||len(x.scopedDecls)!=o.scope.Len(){return no,false}
    for i,v:=range x.formalArgs{if f.Args.At(i)!=v{return no,false}}
    for i,v:=range x.formalReturns{if f.Returns.At(i)!=v{return no,false}}
    for i,v:=range x.pres{if f.Pres.At(i)!=v{return no,false}}
    for i,v:=range x.posts{if f.Posts.At(i)!=v{return no,false}}
    for i,v:=range x.scopedDecls{if o.scope.At(i)!=v{return no,false}}
    body,present:=x.body.Unpack()
    if present!=f.Body.IsDefined()||(present&&body!=f.Body.Get()){return no,false}
    return f,true
}
func ScopedSourceDefaultMethodScope(x *Method)(sourcewritervec.SourceWriterEffectVector[Declaration],bool){
    if _,known:=ScopedSourceDefaultMethodFieldsOf(x);!known{return sourcewritervec.SourceWriterEffectVector[Declaration]{},false}
    return x.sourceDefaultMethod.scope,true
}

// Actual Method Nodes.subnodes first-list extractor args++returns++
// pres++posts++body.toSeq. The body Some produces one actual source
// List cell, None Nil. Method is not Typed; no extra type child.
func ScopedSourceDefaultMethodSubnodes(x *Method)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    f,known:=ScopedSourceDefaultMethodFieldsOf(x);if !known{return no,false}
    args,known:=sourcewritervec.CovariantView[*LocalVarDecl,Node](f.Args);if !known{return no,false}
    returns,known:=sourcewritervec.CovariantView[*LocalVarDecl,Node](f.Returns);if !known{return no,false}
    first,known:=sourcewritervec.Concat(args,returns);if !known{return no,false}
    pres,known:=sourcewritervec.CovariantView[Exp,Node](f.Pres);if !known{return no,false}
    second,known:=sourcewritervec.Concat(first,pres);if !known{return no,false}
    posts,known:=sourcewritervec.CovariantView[Exp,Node](f.Posts);if !known{return no,false}
    combined,known:=sourcewritervec.Concat(second,posts);if !known{return no,false}
    if f.Body.IsEmpty(){return combined,true}
    list:=sourceTriggerListCons[Node](f.Body.Get(),nil)
    return sourcewritervec.AppendIterableResult(combined,sourceTriggerListValues(list))
}

// Actual source Method primary constructor selected by mirror: only
// metadata recreation with unchanged retained first-list products is
// admitted here. Do not infer a new source owner from changed native
// slices, and do not call ordinary NewMethod to duplicate eager labels.
func scopedSourceDefaultMethodMirror(x *Method,children []any)(*Method,bool){
    f,known:=ScopedSourceDefaultMethodFieldsOf(x)
    if !known||len(children)!=9{return nil,false}
    name,ok:=children[0].(string);if !ok||name!=x.name{return nil,false}
    args,ok:=children[1].([]*LocalVarDecl);if !ok||len(args)!=len(x.formalArgs)||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.formalArgs).Pointer(){return nil,false}
    returns,ok:=children[2].([]*LocalVarDecl);if !ok||len(returns)!=len(x.formalReturns)||reflect.ValueOf(returns).Pointer()!=reflect.ValueOf(x.formalReturns).Pointer(){return nil,false}
    pres,ok:=children[3].([]Exp);if !ok||len(pres)!=len(x.pres)||reflect.ValueOf(pres).Pointer()!=reflect.ValueOf(x.pres).Pointer(){return nil,false}
    posts,ok:=children[4].([]Exp);if !ok||len(posts)!=len(x.posts)||reflect.ValueOf(posts).Pointer()!=reflect.ValueOf(x.posts).Pointer(){return nil,false}
    body,ok:=children[5].(rt.Option[*Seqn]);if !ok{return nil,false}
    value,present:=body.Unpack();if present!=f.Body.IsDefined()||(present&&value!=f.Body.Get()){return nil,false}
    pos,pok:=children[6].(Position);info,iok:=children[7].(Info);trafo,tok:=children[8].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,v:=range []any{pos,info,trafo}{rv:=reflect.ValueOf(v);if rv.Kind()==reflect.Pointer&&rv.IsNil(){return nil,false}}
    return ScopedSourceNewDefaultMethod(name,f,pos,info,trafo)
}
