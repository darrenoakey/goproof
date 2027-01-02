// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected ContextVisitor's unchanged fixed-product path of
// Strategy.scala TopDown + Rewritable.withChildren. No arbitrary
// collection/product traversal admitted by this closed receiver test.
package silver

import "math/big"

func sourcePermissionFixedStrategyClass(n Node)bool{
    if !sourcePureFunctionNodeOwned(n){return false}
    if t,ok:=n.(Type);ok{
        switch t.(type){
        case *IntT,*BoolT,*PermT,*RefT,*WandT,*InternalTypeObjT,*TypeVar,*SeqType,*SetType,*MultisetType,*MapType:
            _,known:=SourceMeasureTypeTag(t);return known
        default:return false
        }
    }
    switch n.(type){
    case *MagicWand,*Unfolding,*Applying,*LabelledOld:
        return true
    }
    _,known:=ScopedSourceSelectedExpGetters(n)
    return known
}
// Source exact fixed slot value, either a retained Node pointer or
// one of the actually selected scalar String/BigInt fields. The
// preserved original reference is a same-object shortcut only, not
// an arbitrary product or host equality law.
func sourcePermissionFixedSlotEqual(a,b any)(bool,bool){
    switch x:=a.(type){
    case Node:
        y,ok:=b.(Node)
        if !ok||!sourcePureFunctionNodeOwned(x)||!sourcePureFunctionNodeOwned(y){return false,false}
        if x==y{return true,true}
        return false,false // selected ContextVisitor never changes node
    case string:
        y,ok:=b.(string);if !ok{return false,false}
        return SourceCauseStringEqual(x,y)
    case *big.Int:
        y,ok:=b.(*big.Int);if !ok||x==nil||y==nil{return false,false}
        if x==y{return true,true}
        return false,false
    default:return false,false
    }
}
func sourcePermissionFixedChildren(n Node)([]any,bool){
    if !sourcePermissionFixedStrategyClass(n){return nil,false}
    // Actual first demand of Rewritable.children; explicit concrete
    // product admitted above, compare its exact native slot occurrence.
    children:=n.Children()
    fields:=n.ProductElements()
    if len(children)!=len(fields){return nil,false}
    for i,c:=range children{
        same,known:=sourcePermissionFixedSlotEqual(c,fields[i])
        if !known||!same{return nil,false}
    }
    // Existing lazy Children remains a native ordered projection.
    // Never manufacture its source List identity from this slice.
    return children,true
}
func sourcePermissionFixedStrategy(n Node,rewrite func(Node)(Node,bool))(Node,bool){
    children,known:=sourcePermissionFixedChildren(n)
    if !known||rewrite==nil{return nil,false}
    mapValue:=func(v any)(any,bool){
        if child,ok:=v.(Node);ok{
            next,known:=rewrite(child)
            if !known||!sourcePureFunctionNodeOwned(next){return nil,false}
            return next,true
        }
        // Original scalar Strategy match fallback returns same value.
        same,known:=sourcePermissionFixedSlotEqual(v,v)
        return v,known&&same
    }
    var mapped,tail *scopedSourceTriggerList[any]
    for _,v:=range children{
        value,known:=mapValue(v);if !known{return nil,false}
        next:=sourceTriggerListCons[any](value,nil)
        if mapped==nil{mapped=next}else{tail.tail=next}
        tail=next
    }
    // Actual second lazy Children demand before source List.equals.
    native:=n.Children()
    if len(native)!=len(children){return nil,false}
    for i,v:=range native{
        same,known:=sourcePermissionFixedSlotEqual(v,children[i])
        if !known||!same{return nil,false}
    }
    // Actual List.map positive results have wholly fresh cells (so
    // no shared-tail shortcut), and empty retains canonical Nil.
    current:=mapped
    for _,v:=range native{
        if current==nil{return nil,false}
        same,known:=sourcePermissionFixedSlotEqual(v,current.head)
        if !known||!same{return nil,false}
        current=current.tail
    }
    if current!=nil{return nil,false}
    // ContextVisitor rule never changes any source node; only the
    // actual unchanged withChildren path is qualified here.
    return n,true
}
