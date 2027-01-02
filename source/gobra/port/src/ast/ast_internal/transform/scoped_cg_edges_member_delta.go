// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned CGEdgesTerminationTransform.scala:27–29,142–144,229–233,250–255.
// Actual immutable Set[Member], source diff/appendedAll projection and
// typed method-map delta. Dormant until actual source traversal binds it.
package transform

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
)

type scopedCGEdgesChanges struct{
    ops *scalachamp.Ops[in.Member]
    remove scalachamp.Set[in.Member]
    add scalachamp.Set[in.Member]
    delta in.SourceMethodMap
}

func scopedCGEdgesEmptyChanges(table *in.LookupTable)(scopedCGEdgesChanges,bool){
    ops,ok:=scalachamp.NewOps(in.ScopedCGMemberHash,in.ScopedCGMemberEqual,in.ScopedCGMemberSame)
    if !ok{return scopedCGEdgesChanges{},false}
    remove,ok:=scalachamp.Empty(ops,scalachamp.SetFactory)
    if !ok{return scopedCGEdgesChanges{},false}
    add,ok:=scalachamp.Empty(ops,scalachamp.SetFactory)
    if !ok{return scopedCGEdgesChanges{},false}
    delta,ok:=scopedCGEdgesEmptyMethodDelta(table)
    if !ok{return scopedCGEdgesChanges{},false}
    return scopedCGEdgesChanges{ops:ops,remove:remove,add:add,delta:delta},true
}

// These are the three actual source updates after constructing newMember.
// Do not eagerly hash nested members: Set0–4 can retain/compare without
// a hash demand, and source promotion chooses the actual Set factory.
func (c scopedCGEdgesChanges) impure(old,newMember *in.Method,proxy *in.MethodProxy)(scopedCGEdgesChanges,bool){
    if old==nil||newMember==nil{return scopedCGEdgesChanges{},false}
    var ok bool
    c.remove,ok=c.remove.Add(old)
    if !ok{return scopedCGEdgesChanges{},false}
    c.add,ok=c.add.Add(newMember)
    if !ok{return scopedCGEdgesChanges{},false}
    c.delta,ok=scopedCGEdgesImpureMethodDelta(c.delta,proxy,newMember)
    if !ok{return scopedCGEdgesChanges{},false}
    return c,true
}

// Actual source order: remove old, add transformed, add fallback; map
// fallbackProxy->fallbackFunction first and proxy->transformed second.
func (c scopedCGEdgesChanges) pure(old,transformed,fallback *in.PureMethod,proxy,fallbackProxy *in.MethodProxy)(scopedCGEdgesChanges,bool){
    if old==nil||transformed==nil||fallback==nil{return scopedCGEdgesChanges{},false}
    var ok bool
    c.remove,ok=c.remove.Add(old)
    if !ok{return scopedCGEdgesChanges{},false}
    c.add,ok=c.add.Add(transformed)
    if !ok{return scopedCGEdgesChanges{},false}
    c.add,ok=c.add.Add(fallback)
    if !ok{return scopedCGEdgesChanges{},false}
    c.delta,ok=scopedCGEdgesPureMethodDelta(c.delta,fallbackProxy,fallback,proxy,transformed)
    if !ok{return scopedCGEdgesChanges{},false}
    return c,true
}

// The source left Vector's element projection is still the actual native
// Program.Members slice. Explicit result classification preserves the
// source factory branch, not an invented Vector identity. The suffix is
// an immutable Set (never a Vector), so any nonempty suffix produces a
// fresh Vector, including Vector0.appendedAll(Set). A zero suffix reuses
// the diff result; its canonical-empty/fresh/reuse classification holds.
func (c scopedCGEdgesChanges) members(left []in.Member)([]in.Member,scalachamp.VectorDiffResult,bool){
    if !c.remove.Valid()||!c.add.Valid(){return nil,scalachamp.VectorDiffReuseLeft,false}
    // Source methodsToRemove.toSeq, then the concrete Vector.diff.
    remove,ok:=c.remove.Elements()
    if !ok{return nil,scalachamp.VectorDiffReuseLeft,false}
    kept,branch,ok:=scalachamp.DiffVector(left,remove,c.ops)
    if !ok{return nil,scalachamp.VectorDiffReuseLeft,false}
    // Source Vector.appendedAll consults suffix.knownSize first.
    count:=c.add.Len()
    if count==0{return kept,branch,true}
    if uint64(len(kept))+uint64(count)>uint64(1<<31-1){return nil,scalachamp.VectorDiffReuseLeft,false}
    out:=make([]in.Member,len(kept),len(kept)+count)
    copy(out,kept)
    // For a Set suffix every actual Vector appendedAll branch visits the
    // suffix encounter order; no rehash, re-sort, or duplicate filtering.
    if !c.add.Each(func(m in.Member)bool{out=append(out,m);return true}){
        return nil,scalachamp.VectorDiffReuseLeft,false
    }
    return out,scalachamp.VectorDiffFresh,true
}

// Actual final Program constructor evaluation order: original types,
// members.diff(...).appendedAll(...), table.merge(new LookupTable(delta)),
// original Info. The owner still needs to bind actual scoped traversal;
// unknown nested product hashing is a technical refusal, not no change.
func (c scopedCGEdgesChanges) finish(p *in.Program)(*in.Program,bool){
    if p==nil{return nil,false}
    types:=p.Types
    members,_,ok:=c.members(p.Members)
    if !ok{return nil,false}
    table,ok:=scopedCGEdgesMergeMethodDelta(p.Table,c.delta)
    if !ok{return nil,false}
    return in.NewProgram(types,members,table,p.Info),true
}
