// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar.scala4816–4831 and internal Program.scala628–636
// direct quantifier first-list retained variable/Trigger Vectors.
package internal

import "gobra-direct/reporting"

type SourceInternalQuantifierFields struct{
    Vars SourceDesugarResultVector[*BoundVar]
    Triggers SourceDesugarResultVector[*Trigger]
}
type sourceInternalQuantifierOwner struct{
    self Node
    fields SourceInternalQuantifierFields
    body Node
}
func sourceInternalQuantifierFields(o *sourceInternalQuantifierOwner,self Node,vars []*BoundVar,triggers []*Trigger,body Node)(SourceInternalQuantifierFields,bool){
    var no SourceInternalQuantifierFields
    if o==nil||o.self!=self||!sourceWriterNodeRef(o.body,body){return no,false}
    f:=o.fields
    if !sourceMemberNodeVectorBound(f.Vars,vars)||!sourceMemberNodeVectorBound(f.Triggers,triggers){return no,false}
    return f,true
}
func NewSourcePureForall(fields SourceInternalQuantifierFields,body Expr,info reporting.ParserInfo)*PureForall{
    x:=NewPureForall(fields.Vars.Values(),fields.Triggers.Values(),body,info)
    x.sourceQuantifier=&sourceInternalQuantifierOwner{self:x,fields:fields,body:body}
    return x
}
func(x *PureForall)ScopedSourceQuantifierMarked()bool{return x!=nil&&x.sourceQuantifier!=nil}
func(x *PureForall)ScopedSourceQuantifierFields()(SourceInternalQuantifierFields,bool){
    if x==nil{return SourceInternalQuantifierFields{},false}
    return sourceInternalQuantifierFields(x.sourceQuantifier,x,x.Vars,x.Triggers,x.Body)
}
func NewSourceExists(fields SourceInternalQuantifierFields,body Expr,info reporting.ParserInfo)*Exists{
    x:=NewExists(fields.Vars.Values(),fields.Triggers.Values(),body,info)
    x.sourceQuantifier=&sourceInternalQuantifierOwner{self:x,fields:fields,body:body}
    return x
}
func(x *Exists)ScopedSourceQuantifierMarked()bool{return x!=nil&&x.sourceQuantifier!=nil}
func(x *Exists)ScopedSourceQuantifierFields()(SourceInternalQuantifierFields,bool){
    if x==nil{return SourceInternalQuantifierFields{},false}
    return sourceInternalQuantifierFields(x.sourceQuantifier,x,x.Vars,x.Triggers,x.Body)
}
func NewSourceSepForall(fields SourceInternalQuantifierFields,body Assertion,info reporting.ParserInfo)*SepForall{
    x:=NewSepForall(fields.Vars.Values(),fields.Triggers.Values(),body,info)
    x.sourceQuantifier=&sourceInternalQuantifierOwner{self:x,fields:fields,body:body}
    return x
}
func(x *SepForall)ScopedSourceQuantifierMarked()bool{return x!=nil&&x.sourceQuantifier!=nil}
func(x *SepForall)ScopedSourceQuantifierFields()(SourceInternalQuantifierFields,bool){
    if x==nil{return SourceInternalQuantifierFields{},false}
    return sourceInternalQuantifierFields(x.sourceQuantifier,x,x.Vars,x.Triggers,x.Body)
}
