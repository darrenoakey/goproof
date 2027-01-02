// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// Ast.scala108–112; Visitor.scala15–20,109–119; Nodes.scala.
// Actual selected source Visitor.hasSubnode pre-order demand and
// structural found==toFind then found!=parent. Not pointer-only
// ancestry, not arbitrary extension traversal or trigger dispatch.
package silver

import "reflect"

// Proper subnode predicate has an actual typed expression target.
// A selected concrete Type subnode cannot equal that source Exp
// class, but must remain in the actual original subnode traversal.
func sourceTriggerSubnodeOwner(n Node)bool{
    if e,ok:=n.(Exp);ok{
        _,known:=sourceTriggerExpressionKeyClass(e)
        return known
    }
    t,ok:=n.(Type)
    if !ok{return false}
    // Only the concrete selected Type family of the source key law;
    // no map-backed Domain/ADT/backend type traversal or plugin.
    switch t.(type){
    case *IntT,*BoolT,*PermT,*RefT,*InternalTypeObjT,*WandT,
        *TypeVar,*SeqType,*SetType,*MultisetType,*MapType:
    default:return false
    }
    _,known:=SourceMeasureTypeTag(t)
    if !known{return false}
    v:=reflect.ValueOf(t)
    if v.Kind()!=reflect.Pointer||v.IsNil(){return false}
    owner,ok:=t.(interface{Self()any})
    return ok&&owner.Self()==t
}

// Actual selected Visitor.hasSubnode(sourceParent,target) operation.
// Source existsDefined exits on the first true current-node predicate,
// BEFORE requesting that node's subnodes. A structurally equal copy of
// the parent is excluded just as the original source found != parent
// guard dictates; pointer inequality alone is not enough.
func ScopedSourceTriggerHasSubnode(parent,target Exp)(bool,bool){
    if !sourceTriggerSubnodeOwner(parent)||!sourceTriggerSubnodeOwner(target){return false,false}
    return sourceTriggerHasSubnodeVisit(parent,parent,target,make(map[Node]bool))
}
func sourceTriggerHasSubnodeVisit(n Node,parent,target Exp,active map[Node]bool)(bool,bool){
    if !sourceTriggerSubnodeOwner(n)||active[n]{return false,false}
    active[n]=true
    defer delete(active,n)
    if e,ok:=n.(Exp);ok{
        same,known:=ScopedSourceTriggerExpressionEqual(e,target)
        if !known{return false,false}
        if same{
            equalParent,known:=ScopedSourceTriggerExpressionEqual(e,parent)
            if !known{return false,false}
            if !equalParent{return true,true}
        }
    }
    // Selected Type class is disjoint from Exp; no arbitrary value
    // equality or early type pruning is needed. Preserve source order.
    for _,child:=range Nodes.Subnodes(n){
        found,known:=sourceTriggerHasSubnodeVisit(child,parent,target,active)
        if !known||found{return found,known}
    }
    return false,true
}
