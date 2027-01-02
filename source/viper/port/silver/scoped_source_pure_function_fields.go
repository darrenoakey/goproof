// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Silver Function Program.scala465–493 primary source
// fields and eager formalArgs covariance to scopedDecls.
package silver

import(
    "reflect"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
type ScopedSourcePureFunctionFields struct{
    Args sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
    Pres,Posts sourcewritervec.SourceWriterEffectVector[Exp]
    Body sourceoption.Option[Exp]
}
type scopedSourcePureFunctionOwner struct{
    self *Function
    name string
    typ Type
    fields ScopedSourcePureFunctionFields
    scope sourcewritervec.SourceWriterEffectVector[Declaration]
    checkResult sourcewritervec.SourceWriterEffectVector[*ConsistencyError] // set inside original lazy check initialization
}
func sourcePureFunctionNodeOwned(n Node)bool{
    v:=reflect.ValueOf(n)
    if !v.IsValid()||v.Kind()!=reflect.Pointer||v.IsNil(){return false}
    owner,ok:=n.(interface{Self()any})
    if !ok{return false}
    w:=reflect.ValueOf(owner.Self())
    return w.IsValid()&&w.Type()==v.Type()&&!w.IsNil()&&w.Pointer()==v.Pointer()
}
func sourcePureFunctionBodyProjection(o sourceoption.Option[Exp])(rt.Option[Exp],bool){
    if !o.Known(){return rt.None[Exp](),false}
    if o.IsEmpty(){return rt.None[Exp](),true}
    value:=o.Get()
    if !scopedSourceGoCallFixedOwned(value){return rt.None[Exp](),false}
    return rt.Some(value),true
}
func scopedSourcePureFunctionFieldsAdmitted(typ Type,f ScopedSourcePureFunctionFields)bool{
    if !sourcePureFunctionNodeOwned(typ)||!sourcewritervec.SameCanonical(f.Args,f.Pres)||!sourcewritervec.SameCanonical(f.Args,f.Posts)||!f.Body.Known(){return false}
    for i:=0;i<f.Args.Len();i++{v:=f.Args.At(i);if v==nil||v.Self()!=v{return false}}
    for _,es:=range []sourcewritervec.SourceWriterEffectVector[Exp]{f.Pres,f.Posts}{
        for i:=0;i<es.Len();i++{if !scopedSourceGoCallFixedOwned(es.At(i)){return false}}
    }
    return f.Body.IsEmpty()||scopedSourceGoCallFixedOwned(f.Body.Get())
}
func ScopedSourceNewPureFunction(name string,typ Type,f ScopedSourcePureFunctionFields,pos Position,info Info,errT ErrorTrafo)(*Function,bool){
    if !scopedSourcePureFunctionFieldsAdmitted(typ,f){return nil,false}
    body,known:=sourcePureFunctionBodyProjection(f.Body);if !known{return nil,false}
    x:=NewFunction(name,f.Args.Values(),typ,f.Pres.Values(),f.Posts.Values(),body,pos,info,errT)
    // Actual source val scopedDecls = formalArgs; same original Vec,
    // covariance only, no second source Vector allocation.
    scope,known:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](f.Args)
    if !known{return nil,false}
    x.sourcePureFunction=&scopedSourcePureFunctionOwner{self:x,name:name,typ:typ,fields:f,scope:scope}
    _,known=ScopedSourcePureFunctionFieldsOf(x)
    return x,known
}
func ScopedSourcePureFunctionMarked(x *Function)bool{return x!=nil&&x.sourcePureFunction!=nil}
func ScopedSourcePureFunctionFieldsOf(x *Function)(ScopedSourcePureFunctionFields,bool){
    var no ScopedSourcePureFunctionFields
    if x==nil||x.Self()!=x||x.sourcePureFunction==nil||x.sourceGlobalFunction!=nil||x.sourceLibraryFunction!=nil||x.sourceParsedFunctionSignature!=nil{return no,false}
    o:=x.sourcePureFunction
    f:=o.fields
    if o.self!=x||o.name!=x.name||o.typ!=x.typ||!scopedSourcePureFunctionFieldsAdmitted(o.typ,f){return no,false}
    same,known:=sourcewritervec.Same(f.Args,o.scope)
    if !known||!same||len(x.formalArgs)!=f.Args.Len()||len(x.scopedDecls)!=o.scope.Len()||len(x.pres)!=f.Pres.Len()||len(x.posts)!=f.Posts.Len(){return no,false}
    for i,v:=range x.formalArgs{if f.Args.At(i)!=v||o.scope.At(i)!=x.scopedDecls[i]{return no,false}}
    for i,v:=range x.pres{if f.Pres.At(i)!=v{return no,false}}
    for i,v:=range x.posts{if f.Posts.At(i)!=v{return no,false}}
    value,present:=x.body.Unpack()
    if present!=f.Body.IsDefined(){return no,false}
    if present&&value!=f.Body.Get(){return no,false}
    return f,true
}
func ScopedSourcePureFunctionScope(x *Function)(sourcewritervec.SourceWriterEffectVector[Declaration],bool){
    if _,known:=ScopedSourcePureFunctionFieldsOf(x);!known{return sourcewritervec.SourceWriterEffectVector[Declaration]{},false}
    return x.sourcePureFunction.scope,true
}
// Actual metadata-only reconstruction through the previously resolved
// mirror and original retained lazy first-list children. Rebind the
// same source owners to the new constructor, no recomputed collection.
func scopedSourcePureFunctionWithMeta(x *Function,constructor func([]any)any,second []any)(*Function,bool){
    f,known:=ScopedSourcePureFunctionFieldsOf(x);if !known{return nil,false}
    children:=x.Children()
    if len(children)!=6||len(second)!=3{return nil,false}
    name,ok:=children[0].(string);if !ok||name!=x.name{return nil,false}
    args,ok:=children[1].([]*LocalVarDecl);if !ok||len(args)!=len(x.formalArgs)||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.formalArgs).Pointer(){return nil,false}
    t,ok:=children[2].(Type);if !ok||t!=x.typ{return nil,false}
    pres,ok:=children[3].([]Exp);if !ok||len(pres)!=len(x.pres)||reflect.ValueOf(pres).Pointer()!=reflect.ValueOf(x.pres).Pointer(){return nil,false}
    posts,ok:=children[4].([]Exp);if !ok||len(posts)!=len(x.posts)||reflect.ValueOf(posts).Pointer()!=reflect.ValueOf(x.posts).Pointer(){return nil,false}
    body,ok:=children[5].(rt.Option[Exp]);if !ok{return nil,false}
    value,present:=body.Unpack();if present!=f.Body.IsDefined()||(present&&value!=f.Body.Get()){return nil,false}
    result,ok:=constructor(rt.Concat(children,second)).(*Function)
    if !ok||result==nil||result.Self()!=result{return nil,false}
    result.sourcePureFunction=&scopedSourcePureFunctionOwner{self:result,name:x.name,typ:x.typ,fields:f,scope:x.sourcePureFunction.scope}
    _,known=ScopedSourcePureFunctionFieldsOf(result)
    return result,known
}

// Actual Nodes.subnodes Function extractor: formalArgs ++ pres ++
// posts ++ body (Option IterableOnce); the final Typed arm then appends
// a fresh singleton source Seq(typ). The selected fitting Vector
// observations preserve every empty-side identity, no native concat.
func ScopedSourcePureFunctionSubnodes(x *Function)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    f,known:=ScopedSourcePureFunctionFieldsOf(x);if !known{return no,false}
    args,known:=sourcewritervec.CovariantView[*LocalVarDecl,Node](f.Args);if !known{return no,false}
    pres,known:=sourcewritervec.CovariantView[Exp,Node](f.Pres);if !known{return no,false}
    first,known:=sourcewritervec.Concat(args,pres);if !known{return no,false}
    posts,known:=sourcewritervec.CovariantView[Exp,Node](f.Posts);if !known{return no,false}
    combined,known:=sourcewritervec.Concat(first,posts);if !known{return no,false}
    // Option.knownSize is zero for None, one for Some.
    if f.Body.IsDefined(){combined,known=sourcewritervec.AppendOne(combined,Node(f.Body.Get()));if !known{return no,false}}
    // Actual source Seq(t.typ) is a singleton immutable List. Its
    // unknown knownSize leads to a fresh Vector builder result; the
    // fitting positive outer result and retained value are exact.
    typList:=sourceTriggerListCons[Node](x.Typ(),nil)
    return sourcewritervec.AppendOne(combined,typList.head)
}
func scopedSourceFunctionFieldsOrPanic(x *Function)ScopedSourcePureFunctionFields{
    f,known:=ScopedSourcePureFunctionFieldsOf(x)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function fields"})}
    return f
}
// Original Function.isValid uses six separate full for-yield map +
// contains(true) guards. Preserve complete callbacks even if the
// first mapped value is true, then repeat concat/map for each guard.
// Individual existing contains visitors remain a source frontier.
func scopedSourceFunctionContainsVector(f ScopedSourcePureFunctionFields,test func(Exp)bool)bool{
    operands,known:=sourcewritervec.Concat(f.Pres,f.Posts)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function validity concat"})}
    mapped,known:=sourcewritervec.Map(operands,func(e Exp)(bool,bool){return test(e),true})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function validity map"})}
    for i:=0;i<mapped.Len();i++{if mapped.At(i){return true}}
    return false
}
func scopedSourceFunctionContainsBody(f ScopedSourcePureFunctionFields,test func(Exp)bool)bool{
    var mapped sourceoption.Option[bool]
    if f.Body.IsEmpty(){mapped=sourceoption.None[bool]()}else{mapped=sourceoption.Some(test(f.Body.Get()))}
    return mapped.IsDefined()&&mapped.Get()
}
func scopedSourcePureFunctionValid(x *Function)bool{
    f:=scopedSourceFunctionFieldsOrPanic(x)
    if scopedSourceFunctionContainsVector(f,func(e Exp)bool{return Node_Contains2[*MagicWand](e)}){return false}
    if scopedSourceFunctionContainsBody(f,func(e Exp)bool{return Node_Contains2[*MagicWand](e)}){return false}
    if scopedSourceFunctionContainsVector(f,func(e Exp)bool{return Node_Contains2[*CurrentPerm](e)}){return false}
    if scopedSourceFunctionContainsBody(f,func(e Exp)bool{return Node_Contains2[*CurrentPerm](e)}){return false}
    if scopedSourceFunctionContainsVector(f,func(e Exp)bool{return Node_Contains2[*ForPerm](e)}){return false}
    if scopedSourceFunctionContainsBody(f,func(e Exp)bool{return Node_Contains2[*ForPerm](e)}){return false}
    return true
}

// Actual ScalaRunTime._hashCode(Function) hashes declaration-order
// first-list fields; metadata and eager scopedDecls are excluded.
func sourcePureFunctionVectorHash[A Node](v sourcewritervec.SourceWriterEffectVector[A])(uint32,bool){
    if !v.Known(){return 0,false}
    hashes:=make([]uint32,v.Len())
    for i:=range hashes{
        var known bool
        hashes[i],known=ScopedSourceFunctionChildHash(v.At(i))
        if !known{return 0,false}
    }
    return scalavalue.ScalaStrictSeqValueHash(hashes),true
}
func scopedSourcePureFunctionHash(x *Function,f ScopedSourcePureFunctionFields)(uint32,bool){
    name,known:=scalavalue.ScalaUTF16StringHash(x.name);if !known{return 0,false}
    args,known:=sourcePureFunctionVectorHash(f.Args);if !known{return 0,false}
    typ,known:=SourceTypeHash(x.typ);if !known{return 0,false}
    pres,known:=sourcePureFunctionVectorHash(f.Pres);if !known{return 0,false}
    posts,known:=sourcePureFunctionVectorHash(f.Posts);if !known{return 0,false}
    var body uint32
    if f.Body.IsEmpty(){body,known=scalavalue.ScalaCaseClassValueHash("None")}else{
        h,ok:=ScopedSourceFunctionChildHash(f.Body.Get());if !ok{return 0,false}
        body,known=scalavalue.ScalaCaseClassValueHash("Some",h)
    }
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Function",name,args,typ,pres,posts,body)
}
