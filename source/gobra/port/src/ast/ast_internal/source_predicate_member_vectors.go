// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// Program.scala283–305 and Desugar.scala987–1021,3410–3419.
package internal
import(
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/reporting"
    "gobra-direct/util"
)
type SourcePredicateMemberFields struct{
    Args SourceDesugarResultVector[*ParameterIn]
    Body frontend.SourceAstOption[Assertion]
}
type sourcePredicateMemberOwner struct{
    self Node
    name PredicateProxy
    receiver *ParameterIn
    fields SourcePredicateMemberFields
}
func sourcePredicateBodyNative(body frontend.SourceAstOption[Assertion])(AssertionOpt,bool){
    if !frontend.SourceAstOptionKnown(body){return AssertionOpt{},false}
    if body.IsEmpty(){return AssertionOpt{},true}
    v:=body.Get()
    if !sourceWriterNodeRef(v,v){return AssertionOpt{},false}
    return AssertionOpt{Value:v,Defined:true},true
}
func sourcePredicateMemberBound(o *sourcePredicateMemberOwner,self Node,name PredicateProxy,receiver *ParameterIn,args []*ParameterIn,body AssertionOpt)(SourcePredicateMemberFields,bool){
    if o==nil||o.self!=self||!sourceWriterNodeRef(o.name,name)||o.receiver!=receiver||(receiver!=nil&&!sourceWriterNodeRef(receiver,receiver))||!sourceMemberNodeVectorBound(o.fields.Args,args){return SourcePredicateMemberFields{},false}
    actual,known:=sourcePredicateBodyNative(o.fields.Body)
    if !known||actual.Defined!=body.Defined{return SourcePredicateMemberFields{},false}
    if actual.Defined&&!sourceWriterNodeRef(actual.Value,body.Value){return SourcePredicateMemberFields{},false}
    if !actual.Defined&&body.Value!=nil{return SourcePredicateMemberFields{},false}
    return o.fields,true
}
func(x *FPredicate)ScopedSourcePredicateMemberMarked()bool{return x!=nil&&x.sourcePredicateMember!=nil}
func(x *MPredicate)ScopedSourcePredicateMemberMarked()bool{return x!=nil&&x.sourcePredicateMember!=nil}
func(x *FPredicate)ScopedSourcePredicateMemberFields()(SourcePredicateMemberFields,bool){
    if x==nil{return SourcePredicateMemberFields{},false}
    return sourcePredicateMemberBound(x.sourcePredicateMember,x,x.Name,nil,x.Args,x.Body)
}
func(x *MPredicate)ScopedSourcePredicateMemberFields()(SourcePredicateMemberFields,bool){
    if x==nil{return SourcePredicateMemberFields{},false}
    if x.Receiver==nil{return SourcePredicateMemberFields{},false}
    return sourcePredicateMemberBound(x.sourcePredicateMember,x,x.Name,x.Receiver,x.Args,x.Body)
}
func NewSourceFPredicate(name *FPredicateProxy,f SourcePredicateMemberFields,info reporting.ParserInfo)*FPredicate{
    body,known:=sourcePredicateBodyNative(f.Body);if !known{panic(sourceDesugarResultVectorUnavailable{})}
    x:=NewFPredicate(name,f.Args.Values(),body,info)
    x.sourcePredicateMember=&sourcePredicateMemberOwner{self:x,name:name,fields:f}
    if _,known:=x.ScopedSourcePredicateMemberFields();!known{panic(sourceDesugarResultVectorUnavailable{})}
    return x
}
func NewSourceMPredicate(recv *ParameterIn,name *MPredicateProxy,f SourcePredicateMemberFields,info reporting.ParserInfo)*MPredicate{
    body,known:=sourcePredicateBodyNative(f.Body);if !known{panic(sourceDesugarResultVectorUnavailable{})}
    x:=NewMPredicate(recv,name,f.Args.Values(),body,info)
    x.sourcePredicateMember=&sourcePredicateMemberOwner{self:x,name:name,receiver:recv,fields:f}
    if _,known:=x.ScopedSourcePredicateMemberFields();!known{panic(sourceDesugarResultVectorUnavailable{})}
    return x
}
func sourcePredicateBodyEqual(a,b frontend.SourceAstOption[Assertion])(bool,bool){
    if !frontend.SourceAstOptionKnown(a)||!frontend.SourceAstOptionKnown(b){return false,false}
    if frontend.SameSourceAstOption(a,b){return true,true}
    if a.IsEmpty()||b.IsEmpty(){return a.IsEmpty()&&b.IsEmpty(),true}
    return ScopedCGNodeEqual(a.Get(),b.Get())
}
func sourcePredicateBodyHash(a frontend.SourceAstOption[Assertion])(uint32,bool){
    if !frontend.SourceAstOptionKnown(a){return 0,false}
    if a.IsEmpty(){return util.ScalaCaseClassValueHash("None")}
    h,known:=ScopedCGNodeHash(a.Get());if !known{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}
