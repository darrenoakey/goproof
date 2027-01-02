// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala365–393 Predicate primary fields and eager
// scopedDecls; Nodes.scala member extractor.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type ScopedSourcePredicateFields struct{
    Args sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
    Body sourceoption.Option[Exp]
}
type scopedSourcePredicateOwner struct{
    self *Predicate
    name string
    fields ScopedSourcePredicateFields
    scope sourcewritervec.SourceWriterEffectVector[Declaration]
    check sourcewriterlist.List[*ConsistencyError] // original Predicate check Lazy retained source List
}
func ScopedSourcePredicateMarked(x *Predicate)bool{return x!=nil&&x.sourcePredicate!=nil}
func sourcePredicateFieldsAdmitted(f ScopedSourcePredicateFields)bool{
    if !f.Args.Known()||!f.Body.Known(){return false}
    for i:=0;i<f.Args.Len();i++{a:=f.Args.At(i);if !sourcePureFunctionNodeOwned(a){return false}}
    return f.Body.IsEmpty()||sourcePureFunctionNodeOwned(f.Body.Get())
}
func ScopedSourceNewPredicate(name string,f ScopedSourcePredicateFields,pos Position,info Info,errT ErrorTrafo)(*Predicate,bool){
    if !sourcePredicateFieldsAdmitted(f){return nil,false}
    body:=rt.None[Exp]()
    if f.Body.IsDefined(){body=rt.Some(f.Body.Get())}
    x:=NewPredicate(name,f.Args.Values(),body,pos,info,errT)
    scope,known:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](f.Args)
    if !known{return nil,false}
    x.sourcePredicate=&scopedSourcePredicateOwner{self:x,name:name,fields:f,scope:scope}
    _,known=ScopedSourcePredicateFieldsOf(x)
    return x,known
}
func ScopedSourcePredicateFieldsOf(x *Predicate)(ScopedSourcePredicateFields,bool){
    var no ScopedSourcePredicateFields
    if !ScopedSourcePredicateMarked(x)||x.Self()!=x||x.sourceParsedPredicate!=nil{return no,false}
    o:=x.sourcePredicate;f:=o.fields
    if o.self!=x||o.name!=x.name||!sourcePredicateFieldsAdmitted(f){return no,false}
    same,known:=sourcewritervec.Same(f.Args,o.scope)
    if !known||!same||len(x.formalArgs)!=f.Args.Len()||len(x.scopedDecls)!=o.scope.Len(){return no,false}
    for i,v:=range x.formalArgs{if f.Args.At(i)!=v||o.scope.At(i)!=x.scopedDecls[i]{return no,false}}
    v,present:=x.body.Unpack()
    if present!=f.Body.IsDefined()||(present&&v!=f.Body.Get()){return no,false}
    return f,true
}
func ScopedSourcePredicateScope(x *Predicate)(sourcewritervec.SourceWriterEffectVector[Declaration],bool){
    if _,known:=ScopedSourcePredicateFieldsOf(x);!known{return sourcewritervec.SourceWriterEffectVector[Declaration]{},false}
    return x.sourcePredicate.scope,true
}
func scopedSourcePredicateWithMeta(x *Predicate,constructor func([]any)any,second []any)(*Predicate,bool){
    f,known:=ScopedSourcePredicateFieldsOf(x);if !known{return nil,false}
    children:=x.Children()
    if len(children)!=3||len(second)!=3{return nil,false}
    name,ok:=children[0].(string);if !ok||name!=x.name{return nil,false}
    args,ok:=children[1].([]*LocalVarDecl);if !ok||len(args)!=len(x.formalArgs)||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.formalArgs).Pointer(){return nil,false}
    body,ok:=children[2].(rt.Option[Exp]);if !ok{return nil,false}
    value,present:=body.Unpack();if present!=f.Body.IsDefined()||(present&&value!=f.Body.Get()){return nil,false}
    result,ok:=constructor(rt.Concat(children,second)).(*Predicate)
    if !ok||result==nil||result.Self()!=result{return nil,false}
    result.sourcePredicate=&scopedSourcePredicateOwner{self:result,name:x.name,fields:f,scope:x.sourcePredicate.scope}
    _,known=ScopedSourcePredicateFieldsOf(result)
    return result,known
}
func ScopedSourcePredicateSubnodes(x *Predicate)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    f,known:=ScopedSourcePredicateFieldsOf(x);if !known{return no,false}
    args,known:=sourcewritervec.CovariantView[*LocalVarDecl,Node](f.Args);if !known{return no,false}
    if f.Body.IsEmpty(){return args,true}
    return sourcewritervec.AppendOne(args,Node(f.Body.Get()))
}

// Actual ScalaRunTime._hashCode first-list only; original Lazy owns
// publication. Child products use the same finite source law as Method.
func scopedSourcePredicateHash(x *Predicate,f ScopedSourcePredicateFields)(uint32,bool){
    name,known:=scalavalue.ScalaUTF16StringHash(x.name);if !known{return 0,false}
    args,known:=sourcePureFunctionVectorHash(f.Args);if !known{return 0,false}
    var body uint32
    if f.Body.IsEmpty(){body,known=scalavalue.ScalaCaseClassValueHash("None")}else{
        h,ok:=ScopedSourceFunctionChildHash(f.Body.Get());if !ok{return 0,false}
        body,known=scalavalue.ScalaCaseClassValueHash("Some",h)
    }
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Predicate",name,args,body)
}
