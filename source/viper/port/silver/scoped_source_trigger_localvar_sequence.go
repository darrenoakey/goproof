// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Actual source Silver LocalVar key-law dependencies of
// GenericTriggerGenerator.scala: Seq.contains (_ == elem), selected
// standard Vector/List distinct, and vs1.toSet == vs2.toSet.
// Separate typed source prerequisites, not active generator dispatch.
package silver

import "gobra-direct/viper/deps/scalachamp"

// This operation accepts actual retained ordered Seq values only. Its
// caller must establish that source sequence's occurrence and order.
// Seq.contains is stored == query, NOT indexOf's reversed operands.
func ScopedSourceTriggerLocalVarContains(values []*LocalVar,query *LocalVar)(bool,bool){
    for _,value:=range values{
        equal,known:=SourceLocalVarEqual(value,query)
        if !known||equal{return equal,known}
    }
    return false,true
}

// Selected source Vector and strict List uses share one actual key law.
// Caller must supply the corresponding actual source producer; a slice
// alone is not a proof of a particular collection class.
type ScopedSourceTriggerLocalVarSeqLaw struct{ ops *scalachamp.Ops[*LocalVar] }
func NewScopedSourceTriggerLocalVarSeqLaw()(*ScopedSourceTriggerLocalVarSeqLaw,bool){
    ops,known:=scalachamp.NewOps(SourceLocalVarHash,SourceLocalVarEqual,SourceLocalVarSame)
    if !known{return nil,false}
    return &ScopedSourceTriggerLocalVarSeqLaw{ops},true
}
func(d *ScopedSourceTriggerLocalVarSeqLaw) DistinctVectorValues(values []*LocalVar)([]*LocalVar,bool){
    if d==nil||d.ops==nil{return nil,false}
    return scalachamp.SourceStrictVectorDistinct(values,d.ops)
}
func(d *ScopedSourceTriggerLocalVarSeqLaw) DistinctListValues(values []*LocalVar)([]*LocalVar,bool){
    if d==nil||d.ops==nil{return nil,false}
    return scalachamp.SourceStrictListDistinct(values,d.ops)
}
func(d *ScopedSourceTriggerLocalVarSeqLaw) IndependentSeqToSetsEqual(left,right []*LocalVar)(bool,bool){
    if d==nil||d.ops==nil{return false,false}
    return scalachamp.SourceIndependentSeqToSetsEqual(left,right,d.ops)
}
