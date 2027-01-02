// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Rewritable.scala:34–41, Program.scala constructor products.
// Exact actual internal source field value domain; no rendering or raw
// native reflection equality and no collection occurrence inference.
package internal

import (
    "math/big"
    "reflect"
    base "gobra-direct/frontend/info/base"
    "gobra-direct/reporting"
    "gobra-direct/theory"
    "gobra-direct/util"
)

// The only callers use the same constructor field on both sides.
// Native slice projections of different element types do not prove the
// source runtime Vector/Seq class/identity; do not guess cross-projection
// equality. Actual Node/Type dynamic classes are compared structurally,
// even when reflect.Value static interface versus concrete type differs.
func scopedSourceRewritableFieldEqual(a,b any)(bool,bool){
    if a==nil||b==nil{return a==nil&&b==nil,true}
    at,bt:=reflect.TypeOf(a),reflect.TypeOf(b)
    if (at.Kind()==reflect.Slice||bt.Kind()==reflect.Slice)&&at!=bt{return false,false}
    switch x:=a.(type){
    case *Block:
        // Actual Option[Block] nil projection in MethodSubtypeProof;
        // required Block fields are nonnil in the admitted source domain.
        if y,ok:=b.(*Block);ok{return scopedCGBlockOptionEqual(x,y)}
        if x==nil{return false,false}
        if y,ok:=b.(Node);ok{return ScopedCGNodeEqual(x,y)}
        return false,false
    case *MethodBody:
        if y,ok:=b.(*MethodBody);ok{return scopedCGMethodBodyEqual(x,y)}
        if x==nil{return false,false}
        if y,ok:=b.(Node);ok{return ScopedCGNodeEqual(x,y)}
        return false,false
    case Node:
        y,ok:=b.(Node);if !ok{return false,false}
        return ScopedCGNodeEqual(x,y)
    case reporting.ParserInfo:
        y,ok:=b.(reporting.ParserInfo);if !ok{return false,false}
        return reporting.ScopedSourceParserInfoEqual(x,y)
    case base.BuiltInMemberTag:
        y,ok:=b.(base.BuiltInMemberTag);if !ok{return false,false}
        return scopedSourceCallableTagEqual(x,y)
    case Type,string,bool,*big.Int,theory.Addressability,util.IntegerKind,[]Type,[]*Field,SourceStructFieldsVector:
        return scopedSourceTypeComponentEqual(a,b)
    case util.NumBase,util.GoString:
        return scopedSourceScalarExprComponentEqual(a,b)
    case ExprOpt,AssertionOpt,StmtOpt,TerminationMeasureOpt,*string,
        SourceIndexedExprMap,SourceClosureParamMap,*LookupTable,
        []TopType,[]Member,[]Node,[]BlockDeclaration,[]Stmt,[]Expr,
        []*LocalVar,[]*BoundVar,[]*Trigger,[]TriggerExpr,
        []Assertion,[]TerminationMeasure,[]*util.BackendAnnotation,
        []*PatternMatchCaseExp,[]*PatternMatchCaseAss,[]*PatternMatchCaseStmt,[]MatchPattern:
        return scopedCGNodeFieldEqual(a,b)
    case []*ParameterIn,[]*ParameterOut:
        return scopedCGMethodFieldEqual(a,b)
    case []*GlobalVar,[]*DomainFunc,[]*DomainAxiom,[]*AdtClause:
        return scopedCGMemberFieldEqual(a,b)
    case []ExprOpt,[]struct{F0 string;F1 Expr;F2 bool},
        []struct{F0 Expr;F1 Expr},[]struct{F0 Expr;F1 *ParameterIn}:
        return scopedCGExprFieldEqual(a,b)
    default:
        return false,false
    }
}

// First-list sequence equality has no primitive-first case-class outer
// reordering. Every compared element uses its actual source value law.
func scopedSourceRewritableChildrenEqual(a,b []reflect.Value)(bool,bool){
    if len(a)!=len(b){return false,true}
    for i,v:=range a{
        w:=b[i]
        if !v.IsValid()||!w.IsValid(){
            if v.IsValid()!=w.IsValid(){return false,true}
            continue
        }
        if !v.CanInterface()||!w.CanInterface(){return false,false}
        equal,known:=scopedSourceRewritableFieldEqual(v.Interface(),w.Interface())
        if !known||!equal{return equal,known}
    }
    return true,true
}
