// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// Actual selected impure FunctionLit primary constructor and captured
// Vector[(Expr, Parameter.In)], Program.scala1194–1206,
// Desugar.scala3138–3142 and FunctionInfo source fields.
package internal
import(
    "gobra-direct/reporting"
    "gobra-direct/util"
)
type SourceCapturedAliasEntry = struct{F0 Expr;F1 *ParameterIn}
type sourceFunctionLitCaptureOwner struct{
    self *FunctionLit
    vector SourceDesugarResultVector[*SourceCapturedAliasEntry]
    snapshot []SourceCapturedAliasEntry
}
func sourceFunctionLitCaptureVector(o *sourceFunctionLitCaptureOwner,self *FunctionLit,native []SourceCapturedAliasEntry)(SourceDesugarResultVector[*SourceCapturedAliasEntry],bool){
    if o==nil||o.self!=self||!o.vector.known()||o.vector.Len()!=len(native)||len(o.snapshot)!=len(native){return SourceDesugarResultVector[*SourceCapturedAliasEntry]{},false}
    for i,n:=range native{
        p:=o.vector.At(i)
        if p==nil||!sourceLiteralExprRef(p.F0,n.F0)||!sourceLiteralExprRef(p.F0,o.snapshot[i].F0)||
            !sourceWriterNodeRef(p.F1,n.F1)||!sourceWriterNodeRef(p.F1,o.snapshot[i].F1){return SourceDesugarResultVector[*SourceCapturedAliasEntry]{},false}
    }
    return o.vector,true
}
func(x *FunctionLit)ScopedSourceImpureMarked()bool{return x!=nil&&(x.sourceImpureMember!=nil||x.sourceCapturedAliases!=nil)}
func(x *FunctionLit)ScopedSourceImpureFunctionLitFields()(SourceImpureMemberFields,SourceDesugarResultVector[*SourceCapturedAliasEntry],bool){
    if x==nil{return SourceImpureMemberFields{},SourceDesugarResultVector[*SourceCapturedAliasEntry]{},false}
    f,known:=sourceImpureFieldsBound(x.sourceImpureMember,x,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body)
    if !known{return SourceImpureMemberFields{},SourceDesugarResultVector[*SourceCapturedAliasEntry]{},false}
    captured,known:=sourceFunctionLitCaptureVector(x.sourceCapturedAliases,x,x.Captured)
    if !known{return SourceImpureMemberFields{},SourceDesugarResultVector[*SourceCapturedAliasEntry]{},false}
    return f,captured,true
}
func NewSourceImpureFunctionLit(name *FunctionLitProxy,captured SourceDesugarResultVector[*SourceCapturedAliasEntry],f SourceImpureMemberFields,info reporting.ParserInfo)*FunctionLit{
    args:=f.Args.Values()
    native:=make([]SourceCapturedAliasEntry,captured.Len())
    for i:=range native{
        pair:=captured.At(i)
        if pair==nil{panic(sourceDesugarResultVectorUnavailable{})}
        native[i]=*pair
    }
    results,pres,posts:=f.Results.Values(),f.Pres.Values(),f.Posts.Values()
    terms,annotations:=f.Termination.Values(),f.Annotations.Values()
    body,known:=sourceMemberBodyProjection(f.Body)
    if !known{panic(sourceDesugarResultVectorUnavailable{})}
    p:=NewFunctionLit(name,args,native,results,pres,posts,terms,annotations,body,info)
    p.sourceImpureMember=&sourceImpureMemberOwner{self:p,fields:f}
    p.sourceCapturedAliases=&sourceFunctionLitCaptureOwner{self:p,vector:captured,snapshot:append([]SourceCapturedAliasEntry(nil),native...)}
    return p
}
func sourceCapturedAliasVectorEqual(a,b SourceDesugarResultVector[*SourceCapturedAliasEntry])(bool,bool){
    same,known:=SourceDesugarResultVectorSame(a,b);if !known||same{return same,known}
    if a.Len()!=b.Len(){return false,true}
    for i,p:=range a.retainedValues(){
        q:=b.At(i);if p==nil||q==nil{return false,false}
        if p==q{continue}
        equal,known:=ScopedCGExprEqual(p.F0,q.F0);if !known||!equal{return equal,known}
        equal,known=ScopedSourceParameterInEqual(p.F1,q.F1);if !known||!equal{return equal,known}
    }
    return true,true
}
func sourceCapturedAliasVectorHash(v SourceDesugarResultVector[*SourceCapturedAliasEntry])(uint32,bool){
    if !v.known(){return 0,false}
    hashes:=make([]uint32,0,v.Len())
    for _,p:=range v.retainedValues(){
        if p==nil{return 0,false}
        expr,known:=ScopedCGExprHash(p.F0);if !known{return 0,false}
        param,known:=ScopedSourceParameterInHash(p.F1);if !known{return 0,false}
        h,known:=util.ScalaCaseClassValueHash("Tuple2",expr,param);if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}
