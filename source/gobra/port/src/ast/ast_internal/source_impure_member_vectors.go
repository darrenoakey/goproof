// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// Actual selected Function/Method primary constructor fields;
// Program.scala182–207,225–242, Desugar.scala598–726,810–925.
package internal
import(
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/reporting"
    "gobra-direct/util"
)
// Actual source constructor vectors and body Option, not native
// slices. The enclosing selected primary constructor binds this view
// to its own actual occurrence before publication.
type SourceImpureMemberFields struct{
    Args SourceDesugarResultVector[*ParameterIn]
    Results SourceDesugarResultVector[*ParameterOut]
    Pres,Posts SourceDesugarResultVector[Assertion]
    Termination SourceDesugarResultVector[TerminationMeasure]
    Annotations SourceDesugarResultVector[*util.BackendAnnotation]
    Body frontend.SourceAstOption[*MethodBody]
}
type sourceImpureMemberOwner struct{
    self Node
    fields SourceImpureMemberFields
}
func sourceMemberBodyProjection(body frontend.SourceAstOption[*MethodBody])(*MethodBody,bool){
    if !frontend.SourceAstOptionKnown(body){return nil,false}
    if body.IsEmpty(){return nil,true}
    value:=body.Get()
    return value,value!=nil
}
func sourceMemberNodeVectorBound[A Node](v SourceDesugarResultVector[A],native []A)bool{
    if !v.known()||v.Len()!=len(native){return false}
    for i,x:=range native{if !sourceWriterNodeRef(v.At(i),x){return false}}
    return true
}
func sourceMemberAnnotationVectorBound(v SourceDesugarResultVector[*util.BackendAnnotation],native []*util.BackendAnnotation)bool{
    if !v.known()||v.Len()!=len(native){return false}
    for i,x:=range native{
        if x==nil||v.At(i)!=x{return false}
        if _,known:=x.ScopedSourceValues();!known{return false}
    }
    return true
}
func sourceImpureFieldsBound(o *sourceImpureMemberOwner,self Node,args []*ParameterIn,results []*ParameterOut,pres,posts []Assertion,terms []TerminationMeasure,annotations []*util.BackendAnnotation,body *MethodBody)(SourceImpureMemberFields,bool){
    if o==nil||o.self!=self{return SourceImpureMemberFields{},false}
    f:=o.fields
    if !sourceMemberNodeVectorBound(f.Args,args)||!sourceMemberNodeVectorBound(f.Results,results)||
        !sourceMemberNodeVectorBound(f.Pres,pres)||!sourceMemberNodeVectorBound(f.Posts,posts)||
        !sourceMemberNodeVectorBound(f.Termination,terms)||!sourceMemberAnnotationVectorBound(f.Annotations,annotations){return SourceImpureMemberFields{},false}
    actual,known:=sourceMemberBodyProjection(f.Body)
    if !known||actual!=body{return SourceImpureMemberFields{},false}
    return f,true
}
func(x *Function)ScopedSourceImpureMarked()bool{return x!=nil&&x.sourceImpureMember!=nil}
func(x *Function)ScopedSourceImpureFields()(SourceImpureMemberFields,bool){
    if x==nil{return SourceImpureMemberFields{},false}
    return sourceImpureFieldsBound(x.sourceImpureMember,x,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body)
}
func(x *Method)ScopedSourceImpureMarked()bool{return x!=nil&&x.sourceImpureMember!=nil}
func(x *Method)ScopedSourceImpureFields()(SourceImpureMemberFields,bool){
    if x==nil{return SourceImpureMemberFields{},false}
    return sourceImpureFieldsBound(x.sourceImpureMember,x,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body)
}
func NewSourceImpureFunction(name *FunctionProxy,f SourceImpureMemberFields,info reporting.ParserInfo)*Function{
    body,known:=sourceMemberBodyProjection(f.Body)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    p:=NewFunction(name,f.Args.Values(),f.Results.Values(),f.Pres.Values(),f.Posts.Values(),f.Termination.Values(),f.Annotations.Values(),body,info)
    p.sourceImpureMember=&sourceImpureMemberOwner{self:p,fields:f}
    return p
}
func NewSourceImpureMethod(receiver *ParameterIn,name *MethodProxy,f SourceImpureMemberFields,info reporting.ParserInfo)*Method{
    body,known:=sourceMemberBodyProjection(f.Body)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    p:=NewMethod(receiver,name,f.Args.Values(),f.Results.Values(),f.Pres.Values(),f.Posts.Values(),f.Termination.Values(),f.Annotations.Values(),body,info)
    p.sourceImpureMember=&sourceImpureMemberOwner{self:p,fields:f}
    return p
}
func sourceMemberBodyOptionEqual(a,b frontend.SourceAstOption[*MethodBody])(bool,bool){
    if !frontend.SourceAstOptionKnown(a)||!frontend.SourceAstOptionKnown(b){return false,false}
    if frontend.SameSourceAstOption(a,b){return true,true}
    if a.IsEmpty()||b.IsEmpty(){return a.IsEmpty()&&b.IsEmpty(),true}
    return ScopedCGNodeEqual(a.Get(),b.Get())
}
func sourceMemberBodyOptionHash(v frontend.SourceAstOption[*MethodBody])(uint32,bool){
    if !frontend.SourceAstOptionKnown(v){return 0,false}
    if v.IsEmpty(){return util.ScalaCaseClassValueHash("None")}
    h,known:=ScopedCGNodeHash(v.Get());if !known{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}
func sourceMemberAnnotationVectorEqual(a,b SourceDesugarResultVector[*util.BackendAnnotation])(bool,bool){
    same,known:=SourceDesugarResultVectorSame(a,b);if !known||same{return same,known}
    if a.Len()!=b.Len(){return false,true}
    for i,x:=range a.retainedValues(){
        equal,known:=util.ScopedSourceBackendAnnotationEqual(x,b.At(i));if !known||!equal{return equal,known}
    }
    return true,true
}
func sourceMemberAnnotationVectorHash(v SourceDesugarResultVector[*util.BackendAnnotation])(uint32,bool){
    if !v.known(){return 0,false}
    hashes:=make([]uint32,0,v.Len())
    for _,x:=range v.retainedValues(){
        h,known:=util.ScopedSourceBackendAnnotationHash(x);if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}
