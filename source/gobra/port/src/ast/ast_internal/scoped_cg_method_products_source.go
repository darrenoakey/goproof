// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:182–207 and CGEdgesTerminationTransform.scala.
// Actual Method/PureMethod outer products used by the two source sets.
// No generic Member law; unknown nested source fields remain technical.
package internal

import(
    "gobra-direct/util"
    frontend "gobra-direct/ast/frontend"
)

func scopedCGMethodShape(m Member)(string,[]any,bool){
    switch x:=m.(type){
    case *Method:
        if x!=nil{
            if x.ScopedSourceImpureMarked(){
                f,known:=x.ScopedSourceImpureFields();if !known{return "",nil,false}
                return "Method",[]any{x.Receiver,x.Name,f.Args,f.Results,f.Pres,f.Posts,f.Termination,f.Annotations,f.Body},true
            }
            return "Method",[]any{x.Receiver,x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body},true
        }
    case *PureMethod:
        if x!=nil{
            if x.ScopedSourcePureMarked(){
                f,known:=x.ScopedSourcePureFields();if !known{return "",nil,false}
                return "PureMethod",[]any{x.Receiver,x.Name,f.Args,f.Results,f.Pres,f.Posts,f.Termination,f.Annotations,f.Body,x.IsOpaque},true
            }
            return "PureMethod",[]any{x.Receiver,x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,x.IsOpaque},true
        }
    }
    return "",nil,false
}

func ScopedCGMethodEqual(a,b Member)(bool,bool){
    l,x,lk:=scopedCGMethodShape(a);r,y,rk:=scopedCGMethodShape(b)
    if !lk||!rk{return false,false}
    if a==b{return true,true}
    if l!=r{return false,true}
    end:=len(x)
    if l=="PureMethod"{
        if a.(*PureMethod).ScopedSourcePureMarked()!=b.(*PureMethod).ScopedSourcePureMarked(){return false,false}
        // Scala generated equals tests its primitive isOpaque first;
        // product hash below retains original constructor-list order.
        if x[9].(bool)!=y[9].(bool){return false,true}
        end=9
    }
    for i,v:=range x[:end]{
        same,known:=scopedCGMethodFieldEqual(v,y[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func ScopedCGMethodSame(a,b Member)(bool,bool){
    if _,_,ok:=scopedCGMethodShape(a);!ok{return false,false}
    if _,_,ok:=scopedCGMethodShape(b);!ok{return false,false}
    return a==b,true
}

func scopedCGMethodBodyEqual(a,b *MethodBody)(bool,bool){
    // The native pointer stands for Option[MethodBody] at this field.
    // Nil is the source None projection, not a null body node.
    if a==nil||b==nil{return a==b,true}
    return ScopedCGNodeEqual(a,b)
}

func scopedCGMethodBodyHash(v *MethodBody)(uint32,bool){
    if v==nil{return util.ScalaCaseClassValueHash("None")}
    h,ok:=ScopedCGNodeHash(v)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}

func scopedCGBackendAnnotationsEqual(a,b []*util.BackendAnnotation)(bool,bool){
    if len(a)!=len(b){return false,true}
    for i,v:=range a{
        same,known:=util.ScopedSourceBackendAnnotationEqual(v,b[i])
        if !known||!same{return same,known}
    }
    return true,true
}
func scopedCGBackendAnnotationsHash(v []*util.BackendAnnotation)(uint32,bool){
    hashes:=make([]uint32,0,len(v))
    for _,a:=range v{
        h,ok:=util.ScopedSourceBackendAnnotationHash(a)
        if !ok{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}

func scopedCGMethodFieldEqual(a,b any)(bool,bool){
    switch x:=a.(type){
    case frontend.SourceAstOption[*MethodBody]:
        y,ok:=b.(frontend.SourceAstOption[*MethodBody]);if !ok{return false,false}
        return sourceMemberBodyOptionEqual(x,y)
    case *MethodBody:
        if _,marked:=b.(frontend.SourceAstOption[*MethodBody]);marked{return false,false}
        y,ok:=b.(*MethodBody);if !ok{return false,true}
        return scopedCGMethodBodyEqual(x,y)
    case Node:
        y,ok:=b.(Node);if !ok{return false,true}
        return ScopedCGNodeEqual(x,y)
    case frontend.SourceAstOption[Expr]:
        y,ok:=b.(frontend.SourceAstOption[Expr]);if !ok{return false,false}
        return sourcePureMemberBodyEqual(x,y)
    case ExprOpt:
        if _,marked:=b.(frontend.SourceAstOption[Expr]);marked{return false,false}
        y,ok:=b.(ExprOpt);if !ok{return false,true}
        return scopedCGExprOptionEqual(x,y)
    case SourceDesugarResultVector[*ParameterIn]:
        y,ok:=b.(SourceDesugarResultVector[*ParameterIn]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*ParameterIn:
        if _,marked:=b.(SourceDesugarResultVector[*ParameterIn]);marked{return false,false}
        y,ok:=b.([]*ParameterIn);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[*ParameterOut]:
        y,ok:=b.(SourceDesugarResultVector[*ParameterOut]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*ParameterOut:
        if _,marked:=b.(SourceDesugarResultVector[*ParameterOut]);marked{return false,false}
        y,ok:=b.([]*ParameterOut);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[Assertion]:
        y,ok:=b.(SourceDesugarResultVector[Assertion]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []Assertion:
        if _,marked:=b.(SourceDesugarResultVector[Assertion]);marked{return false,false}
        y,ok:=b.([]Assertion);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[TerminationMeasure]:
        y,ok:=b.(SourceDesugarResultVector[TerminationMeasure]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []TerminationMeasure:
        if _,marked:=b.(SourceDesugarResultVector[TerminationMeasure]);marked{return false,false}
        y,ok:=b.([]TerminationMeasure);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[*util.BackendAnnotation]:
        y,ok:=b.(SourceDesugarResultVector[*util.BackendAnnotation]);if !ok{return false,false}
        return sourceMemberAnnotationVectorEqual(x,y)
    case []*util.BackendAnnotation:
        if _,marked:=b.(SourceDesugarResultVector[*util.BackendAnnotation]);marked{return false,false}
        y,ok:=b.([]*util.BackendAnnotation);if !ok{return false,true}
        return scopedCGBackendAnnotationsEqual(x,y)
    default:return false,false
    }
}

func ScopedCGMethodHash(m Member)(uint32,bool){
    tag,fields,ok:=scopedCGMethodShape(m)
    if !ok{return 0,false}
    hashes:=make([]uint32,0,len(fields))
    for _,f:=range fields{
        h,known:=scopedCGMethodFieldHash(f)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(tag,hashes...)
}

func scopedCGMethodFieldHash(v any)(uint32,bool){
    switch x:=v.(type){
    case frontend.SourceAstOption[*MethodBody]:return sourceMemberBodyOptionHash(x)
    case *MethodBody:return scopedCGMethodBodyHash(x)
    case Node:return ScopedCGNodeHash(x)
    case frontend.SourceAstOption[Expr]:return sourcePureMemberBodyHash(x)
    case ExprOpt:return scopedCGExprOptionHash(x)
    case SourceDesugarResultVector[*ParameterIn]:return sourceWriterNodeVectorHash(x)
    case []*ParameterIn:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*ParameterOut]:return sourceWriterNodeVectorHash(x)
    case []*ParameterOut:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[Assertion]:return sourceWriterNodeVectorHash(x)
    case []Assertion:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[TerminationMeasure]:return sourceWriterNodeVectorHash(x)
    case []TerminationMeasure:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*util.BackendAnnotation]:return sourceMemberAnnotationVectorHash(x)
    case []*util.BackendAnnotation:return scopedCGBackendAnnotationsHash(x)
    case bool:return scopedSourceTypeComponentHash(x)
    default:return 0,false
    }
}
