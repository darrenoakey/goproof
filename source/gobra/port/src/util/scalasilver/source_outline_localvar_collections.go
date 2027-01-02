// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Actual ViperUtil.undeclLocalVarsGobraCopy List concatenation/distinct
// and OutlinesImpl bodyFree.toSet collection prerequisite. A List value
// is projected only in insertion order; no source List identity claim.
package scalasilver

import (
    "gobra-direct/viper/deps/scalachamp"
    vpr "gobra-direct/viper/silver"
)

// A single actual LocalVar key-law object shared by the source outline
// computation. Different domains cannot accidentally merge stored hashes.
type SourceOutlineLocalVarCollections struct{ops *scalachamp.Ops[*vpr.LocalVar]}
func NewSourceOutlineLocalVarCollections()(*SourceOutlineLocalVarCollections,bool){
    ops,known:=scalachamp.NewOps(SourceLocalVarHash,SourceLocalVarEqual,SourceLocalVarSame)
    if !known{return nil,false}
    return &SourceOutlineLocalVarCollections{ops:ops},true
}
func(d *SourceOutlineLocalVarCollections)Distinct(xs []*vpr.LocalVar)([]*vpr.LocalVar,bool){
    if d==nil{return nil,false}
    return scalachamp.SourceStrictListDistinct(xs,d.ops)
}
func(d *SourceOutlineLocalVarCollections)ToSet(xs []*vpr.LocalVar)(scalachamp.Set[*vpr.LocalVar],bool){
    if d==nil||d.ops==nil{return scalachamp.Set[*vpr.LocalVar]{},false}
    // Explicit admitted-domain check only: a compact Set may not call
    // hash and might short-circuit equality. Never publish unknown
    // products via that compact path. These getters are pure; no actual
    // source collection callback is used for this admission.
    for _,x:=range xs{
        if !SourceLocalVarAdmitted(x){return scalachamp.Set[*vpr.LocalVar]{},false}
    }
    if len(xs)==0{return scalachamp.Empty(d.ops,scalachamp.SetFactory)}
    // immutable.Set.from(nonempty List) invokes the generic Set builder;
    // no knownSize or HashSet-specific shortcut is invented.
    b,known:=scalachamp.NewBuilder(d.ops,scalachamp.SetFactory)
    if !known||!b.AddValues(xs){return scalachamp.Set[*vpr.LocalVar]{},false}
    return b.Result(),true
}
