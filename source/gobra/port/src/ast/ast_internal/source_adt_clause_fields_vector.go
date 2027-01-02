// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra Program.scala1647 and Desugar.scala4046–4053,
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Actual internal ADT clause first-list fields Vector[Field] shares
// the already retained source Field-vector typed view, not native slice.
package internal

import "gobra-direct/theory"

type sourceAdtClauseFieldOwner struct{
    self *AdtClauseT
    vector SourceStructFieldsVector
}
func NewSourceAdtClauseT(name string,adt *AdtT,fields SourceStructFieldsVector,addr theory.Addressability)*AdtClauseT{
    p:=NewAdtClauseT(name,adt,fields.Values(),addr)
    p.sourceFields=&sourceAdtClauseFieldOwner{self:p,vector:fields}
    return p
}
func(v SourceStructFieldsVector)matchesFields(native []*Field)bool{
    source,known:=v.retainedFields()
    if !known||len(source)!=len(native){return false}
    for i,p:=range source{if p==nil||p!=native[i]{return false}}
    return true
}
func(t *AdtClauseT)SourceAdtClauseFields()(SourceStructFieldsVector,bool){
    if t==nil||t.sourceFields==nil||t.sourceFields.self!=t{return SourceStructFieldsVector{},false}
    v:=t.sourceFields.vector
    if !v.matchesFields(t.Fields){return SourceStructFieldsVector{},false}
    return v,true
}
