// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Actual internal Program.scala541,572–585,625–628 predicate
// access/trigger source first-list parameter replacement.
package internal

func scopedCGReplacePredicateAccess(op PredicateAccess,m SourceParameterInSubstitutions)(PredicateAccess,bool){
    switch x:=op.(type){
    case *FPredicateAccess:
        if x==nil||!x.ScopedSourcePredicateArgsMarked(){return nil,false}
        original,known:=x.ScopedSourcePredicateArgs();if !known{return nil,false}
        // First actual proxy product, only source String fields.
        if _,known:=scopedSourceProxyProduct(x.Pred);!known{return nil,false}
        elements,known:=scopedCGReplaceExprVector(original.retainedValues(),m)
        if !known{return nil,false}
        mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
        same,known:=sourceLiteralExprVectorEqual(original,mapped)
        if !known{return nil,false}
        if same{return x,true}
        return NewSourceFPredicateAccess(x.Pred,mapped,x.Info),true
    case *MPredicateAccess:
        if x==nil||!x.ScopedSourcePredicateArgsMarked(){return nil,false}
        original,known:=x.ScopedSourcePredicateArgs();if !known{return nil,false}
        recv,known:=scopedCGReplaceExpr(x.Recv,m)
        if !known{return nil,false}
        if _,known:=scopedSourceProxyProduct(x.Pred);!known{return nil,false}
        elements,known:=scopedCGReplaceExprVector(original.retainedValues(),m)
        if !known{return nil,false}
        mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
        same,known:=ScopedCGExprEqual(x.Recv,recv);if !known{return nil,false}
        if same{same,known=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}}
        if same{return x,true}
        return NewSourceMPredicateAccess(recv,x.Pred,mapped,x.Info),true
    case *MemoryPredicateAccess:
        if x==nil{return nil,false}
        arg,known:=scopedCGReplaceExpr(x.Arg,m)
        if !known{return nil,false}
        same,known:=ScopedCGExprEqual(x.Arg,arg)
        if !known{return nil,false}
        if same{return x,true}
        return NewMemoryPredicateAccess(arg,x.Info),true
    }
    return nil,false
}
func scopedCGReplaceAccessiblePredicate(original *AccessiblePredicate,m SourceParameterInSubstitutions)(*AccessiblePredicate,bool){
    if original==nil{return nil,false}
    mapped,known:=scopedCGReplacePredicateAccess(original.Op,m)
    if !known{return nil,false}
    same,known:=ScopedCGNodeEqual(original.Op,mapped)
    if !known{return nil,false}
    if same{return original,true}
    return NewAccessiblePredicate(mapped),true
}
func scopedCGReplaceSelectedTriggerExpr(e TriggerExpr,m SourceParameterInSubstitutions)(TriggerExpr,bool){
    switch x:=e.(type){
    case Expr:return scopedCGReplaceExpr(x,m)
    case *AccessiblePredicate:return scopedCGReplaceAccessiblePredicate(x,m)
    default:return nil,false
    }
}
