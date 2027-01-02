// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// Actual selected PureMethod/PureFunction/PureFunctionLit
// Program.scala194–207,253–265,1208–1222 primary source fields.
package internal

import(
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/reporting"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)
type SourcePureMemberFields struct{
    Args SourceDesugarResultVector[*ParameterIn]
    Results SourceDesugarResultVector[*ParameterOut]
    Pres,Posts SourceDesugarResultVector[Assertion]
    Termination SourceDesugarResultVector[TerminationMeasure]
    Annotations SourceDesugarResultVector[*util.BackendAnnotation]
    Body frontend.SourceAstOption[Expr]
}
type sourcePureMemberOwner struct{
    self Node
    name Proxy
    receiver *ParameterIn
    opaque bool
    fields SourcePureMemberFields
    captured SourceDesugarResultVector[*SourceCapturedAliasEntry]
    captureSnapshot []SourceCapturedAliasEntry
}
func sourcePureMemberBodyProjection(body frontend.SourceAstOption[Expr])(ExprOpt,bool){
    if !frontend.SourceAstOptionKnown(body){return ExprOpt{},false}
    if body.IsEmpty(){return ExprOpt{},true}
    e:=body.Get()
    if !sourceLiteralExprRef(e,e){return ExprOpt{},false}
    return ExprOpt{Value:e,Defined:true},true
}
func sourcePureMemberFieldsBound(o *sourcePureMemberOwner,self Node,name Proxy,receiver *ParameterIn,opaque bool,
    args []*ParameterIn,results []*ParameterOut,pres,posts []Assertion,terms []TerminationMeasure,annotations []*util.BackendAnnotation,body ExprOpt)(SourcePureMemberFields,bool){
    if o==nil||o.self!=self||!sourceWriterNodeRef(o.name,name)||receiver!=o.receiver||opaque!=o.opaque{return SourcePureMemberFields{},false}
    f:=o.fields
    if !sourceMemberNodeVectorBound(f.Args,args)||!sourceMemberNodeVectorBound(f.Results,results)||
        !sourceMemberNodeVectorBound(f.Pres,pres)||!sourceMemberNodeVectorBound(f.Posts,posts)||
        !sourceMemberNodeVectorBound(f.Termination,terms)||!sourceMemberAnnotationVectorBound(f.Annotations,annotations){return SourcePureMemberFields{},false}
    projected,known:=sourcePureMemberBodyProjection(f.Body)
    if !known||projected.Defined!=body.Defined{return SourcePureMemberFields{},false}
    if projected.Defined{if !sourceLiteralExprRef(projected.Value,body.Value){return SourcePureMemberFields{},false}}else if body.Value!=nil{return SourcePureMemberFields{},false}
    return f,true
}
func(x *PureFunction)ScopedSourcePureMarked()bool{return x!=nil&&x.sourcePureMember!=nil}
func(x *PureFunction)ScopedSourcePureFields()(SourcePureMemberFields,bool){
    if x==nil{return SourcePureMemberFields{},false}
    return sourcePureMemberFieldsBound(x.sourcePureMember,x,x.Name,nil,x.IsOpaque,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body)
}
func(x *PureMethod)ScopedSourcePureMarked()bool{return x!=nil&&x.sourcePureMember!=nil}
func(x *PureMethod)ScopedSourcePureFields()(SourcePureMemberFields,bool){
    if x==nil{return SourcePureMemberFields{},false}
    return sourcePureMemberFieldsBound(x.sourcePureMember,x,x.Name,x.Receiver,x.IsOpaque,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body)
}
func(x *PureFunctionLit)ScopedSourcePureMarked()bool{return x!=nil&&x.sourcePureMember!=nil}
func(x *PureFunctionLit)ScopedSourcePureFunctionLitFields()(SourcePureMemberFields,SourceDesugarResultVector[*SourceCapturedAliasEntry],bool){
    var no SourceDesugarResultVector[*SourceCapturedAliasEntry]
    if x==nil{return SourcePureMemberFields{},no,false}
    f,known:=sourcePureMemberFieldsBound(x.sourcePureMember,x,x.Name,nil,false,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body)
    if !known{return SourcePureMemberFields{},no,false}
    o:=x.sourcePureMember
    if !o.captured.known()||o.captured.Len()!=len(x.Captured)||len(o.captureSnapshot)!=len(x.Captured){return SourcePureMemberFields{},no,false}
    for i,n:=range x.Captured{
        p:=o.captured.At(i)
        if p==nil||!sourceLiteralExprRef(p.F0,n.F0)||!sourceLiteralExprRef(p.F0,o.captureSnapshot[i].F0)||
            !sourceWriterNodeRef(p.F1,n.F1)||!sourceWriterNodeRef(p.F1,o.captureSnapshot[i].F1){return SourcePureMemberFields{},no,false}
    }
    return f,o.captured,true
}
func NewSourcePureFunction(name *FunctionProxy,f SourcePureMemberFields,opaque bool,info reporting.ParserInfo)*PureFunction{
    body,known:=sourcePureMemberBodyProjection(f.Body)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    args,results,pres,posts:=f.Args.Values(),f.Results.Values(),f.Pres.Values(),f.Posts.Values()
    terms,annotations:=f.Termination.Values(),f.Annotations.Values()
    rt.Require(f.Results.Len()<=1,nil)
    p:=NewPureFunction(name,args,results,pres,posts,terms,annotations,body,opaque,info)
    p.sourcePureMember=&sourcePureMemberOwner{self:p,name:name,fields:f,opaque:opaque}
    return p
}
func NewSourcePureMethod(receiver *ParameterIn,name *MethodProxy,f SourcePureMemberFields,opaque bool,info reporting.ParserInfo)*PureMethod{
    body,known:=sourcePureMemberBodyProjection(f.Body)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    args,results,pres,posts:=f.Args.Values(),f.Results.Values(),f.Pres.Values(),f.Posts.Values()
    terms,annotations:=f.Termination.Values(),f.Annotations.Values()
    rt.Require(f.Results.Len()<=1,nil)
    p:=NewPureMethod(receiver,name,args,results,pres,posts,terms,annotations,body,opaque,info)
    p.sourcePureMember=&sourcePureMemberOwner{self:p,name:name,receiver:receiver,fields:f,opaque:opaque}
    return p
}
func NewSourcePureFunctionLit(name *FunctionLitProxy,captured SourceDesugarResultVector[*SourceCapturedAliasEntry],f SourcePureMemberFields,info reporting.ParserInfo)*PureFunctionLit{
    args:=f.Args.Values()
    native:=make([]SourceCapturedAliasEntry,captured.Len())
    for i:=range native{p:=captured.At(i);if p==nil{panic(sourceDesugarResultVectorUnavailable{})};native[i]=*p}
    results,pres,posts:=f.Results.Values(),f.Pres.Values(),f.Posts.Values()
    terms,annotations:=f.Termination.Values(),f.Annotations.Values()
    body,known:=sourcePureMemberBodyProjection(f.Body)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    rt.Require(f.Results.Len()<=1,nil)
    p:=NewPureFunctionLit(name,args,native,results,pres,posts,terms,annotations,body,info)
    p.sourcePureMember=&sourcePureMemberOwner{self:p,name:name,fields:f,captured:captured,captureSnapshot:append([]SourceCapturedAliasEntry(nil),native...)}
    return p
}

// Actual immutable Option case-class equality/hash. The actual retained
// Some/None source reference is checked before payload equality.
func sourcePureMemberBodyEqual(a,b frontend.SourceAstOption[Expr])(bool,bool){
    if !frontend.SourceAstOptionKnown(a)||!frontend.SourceAstOptionKnown(b){return false,false}
    if frontend.SameSourceAstOption(a,b){return true,true}
    if a.IsEmpty()||b.IsEmpty(){return a.IsEmpty()&&b.IsEmpty(),true}
    return ScopedCGExprEqual(a.Get(),b.Get())
}
func sourcePureMemberBodyHash(a frontend.SourceAstOption[Expr])(uint32,bool){
    if !frontend.SourceAstOptionKnown(a){return 0,false}
    if a.IsEmpty(){return util.ScalaCaseClassValueHash("None")}
    h,known:=ScopedCGExprHash(a.Get());if !known{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}
