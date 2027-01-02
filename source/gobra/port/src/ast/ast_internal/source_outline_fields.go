// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// Program.scala471–480 actual source Outline vectors, Desugar1929–1964.
package internal
import(
    "gobra-direct/reporting"
    "gobra-direct/util"
)
type SourceOutlineFields struct{
    Pres,Posts SourceDesugarResultVector[Assertion]
    Termination SourceDesugarResultVector[TerminationMeasure]
    Annotations SourceDesugarResultVector[*util.BackendAnnotation]
}
type sourceOutlineFieldsOwner struct{
    self *Outline
    name string
    body Stmt
    trusted bool
    fields SourceOutlineFields
}
func(x *Outline)ScopedSourceOutlineFieldsMarked()bool{return x!=nil&&x.sourceOutlineFields!=nil}
func(x *Outline)ScopedSourceOutlineFields()(SourceOutlineFields,bool){
    if !x.ScopedSourceOutlineFieldsMarked(){return SourceOutlineFields{},false}
    o:=x.sourceOutlineFields;f:=o.fields
    if o.self!=x||o.name!=x.Name||o.trusted!=x.Trusted||!sourceWriterNodeRef(o.body,x.Body)||
       !sourceMemberNodeVectorBound(f.Pres,x.Pres)||!sourceMemberNodeVectorBound(f.Posts,x.Posts)||
       !sourceMemberNodeVectorBound(f.Termination,x.TerminationMeasures)||!sourceMemberAnnotationVectorBound(f.Annotations,x.BackendAnnotations){return SourceOutlineFields{},false}
    return f,true
}
func NewSourceOutline(name string,f SourceOutlineFields,body Stmt,trusted bool,info reporting.ParserInfo)*Outline{
    x:=NewOutline(name,f.Pres.Values(),f.Posts.Values(),f.Termination.Values(),f.Annotations.Values(),body,trusted,info)
    x.sourceOutlineFields=&sourceOutlineFieldsOwner{self:x,name:name,body:body,trusted:trusted,fields:f}
    if _,known:=x.ScopedSourceOutlineFields();!known{panic(sourceDesugarResultVectorUnavailable{})}
    return x
}
