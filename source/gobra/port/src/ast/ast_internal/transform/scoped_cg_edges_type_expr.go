// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned CGEdgesTerminationTransform.scala:262–283.
// Actual source typeAsExpr dispatch, not generic type-expression support.
package transform

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/reporting"
)

// A technical refusal is not the source Violation message for the
// unmatched branch: its actual renderer is not yet bound here. Admit
// precisely the original recursive constructor cases and evaluate every
// child once in source order. No native ToString or type-key fallback.
func scopedCGEdgesTypeAsExpr(t in.Type,src reporting.ParserInfo)(in.Expr,bool){
    switch n:=t.(type){
    case *in.BoolT:
        if n==nil{return nil,false}
        return in.NewBoolTExpr(src),true
    case *in.IntT:
        if n==nil{return nil,false}
        return in.NewIntTExpr(n.Kind,src),true
    case *in.StringT:
        if n==nil{return nil,false}
        return in.NewStringTExpr(src),true
    case *in.PermissionT:
        if n==nil{return nil,false}
        return in.NewPermTExpr(src),true
    case *in.ArrayT:
        if n==nil{return nil,false}
        elem,ok:=scopedCGEdgesTypeAsExpr(n.Elems,src);if !ok{return nil,false}
        return in.NewArrayTExpr(n.Length,elem,src),true
    case *in.SliceT:
        if n==nil{return nil,false}
        elem,ok:=scopedCGEdgesTypeAsExpr(n.Elems,src);if !ok{return nil,false}
        return in.NewSliceTExpr(elem,src),true
    case *in.MapT:
        if n==nil{return nil,false}
        key,ok:=scopedCGEdgesTypeAsExpr(n.Keys,src);if !ok{return nil,false}
        value,ok:=scopedCGEdgesTypeAsExpr(n.Values,src);if !ok{return nil,false}
        return in.NewMapTExpr(key,value,src),true
    case *in.SequenceT:
        if n==nil{return nil,false}
        elem,ok:=scopedCGEdgesTypeAsExpr(n.T,src);if !ok{return nil,false}
        return in.NewSequenceTExpr(elem,src),true
    case *in.SetT:
        if n==nil{return nil,false}
        elem,ok:=scopedCGEdgesTypeAsExpr(n.T,src);if !ok{return nil,false}
        return in.NewSetTExpr(elem,src),true
    case *in.MultisetT:
        if n==nil{return nil,false}
        elem,ok:=scopedCGEdgesTypeAsExpr(n.T,src);if !ok{return nil,false}
        return in.NewMultisetTExpr(elem,src),true
    case *in.MathMapT:
        if n==nil{return nil,false}
        key,ok:=scopedCGEdgesTypeAsExpr(n.Keys,src);if !ok{return nil,false}
        value,ok:=scopedCGEdgesTypeAsExpr(n.Values,src);if !ok{return nil,false}
        return in.NewMathMapTExpr(key,value,src),true
    case *in.OptionT:
        if n==nil{return nil,false}
        elem,ok:=scopedCGEdgesTypeAsExpr(n.T,src);if !ok{return nil,false}
        return in.NewOptionTExpr(elem,src),true
    case *in.DefinedT:
        if n==nil{return nil,false}
        return in.NewDefinedTExpr(n.Name,src),true
    case *in.PointerT:
        if n==nil{return nil,false}
        elem,ok:=scopedCGEdgesTypeAsExpr(n.T,src);if !ok{return nil,false}
        return in.NewPointerTExpr(elem,src),true
    case *in.TupleT:
        if n==nil{return nil,false}
        elems:=make([]in.Expr,len(n.Ts))
        for i,e:=range n.Ts{
            value,ok:=scopedCGEdgesTypeAsExpr(e,src);if !ok{return nil,false}
            elems[i]=value
        }
        return in.NewTupleTExpr(elems,src),true
    case *in.StructT:
        if n==nil{return nil,false}
        fields:=make([]struct{ F0 string; F1 in.Expr; F2 bool },n.Fields.Len())
        for i,f:=range n.Fields.Values(){
            if f==nil{return nil,false}
            name:=f.Name
            value,ok:=scopedCGEdgesTypeAsExpr(f.Typ,src);if !ok{return nil,false}
            fields[i]=struct{ F0 string; F1 in.Expr; F2 bool }{name,value,f.Ghost}
        }
        return in.NewStructTExpr(fields,src),true
    default:return nil,false
    }
}
