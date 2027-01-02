// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:623,644–658,662–668,689–708,769,842,
// 897–925,1016,1085,1118–1147.
// Actual TypeExpr and the generated CGEdges expression products.
// Dormant source-only structural domain; no arbitrary Expr fallback.
package internal

import (
    frontend "gobra-direct/ast/frontend"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

type scopedCGExprProduct struct {
    tag string
    fields []any
    kind uint8 // 1 Var, 2 scalar, 3 named compound
}

func scopedCGExprShape(e Expr)(scopedCGExprProduct,bool){
    if v,ok:=e.(Var);ok{
        if p,known:=scopedSourceVarProduct(v);known{return scopedCGExprProduct{tag:p.tag,kind:1},true}
        return scopedCGExprProduct{},false
    }
    if tag,_,known:=scopedSourceScalarExprProduct(e);known{return scopedCGExprProduct{tag:tag,kind:2},true}
    // Constructor fields only. No derived typ/operator or second-list Info.
    // Three permission source constructors explicitly include Info in their first list.
    switch x:=e.(type){
    case *FullPerm:
        if x!=nil{return scopedCGExprProduct{tag:"FullPerm",fields:[]any{x.Info},kind:3},true}
    case *NoPerm:
        if x!=nil{return scopedCGExprProduct{tag:"NoPerm",fields:[]any{x.Info},kind:3},true}
    case *WildcardPerm:
        if x!=nil{return scopedCGExprProduct{tag:"WildcardPerm",fields:[]any{x.Info},kind:3},true}
    case *SequenceLit:
        if x!=nil{return scopedCGExprProduct{tag:"SequenceLit",fields:[]any{x.Length,x.MemberType,x.Elems},kind:3},true}
    case *ArrayLit:
        if x!=nil{return scopedCGExprProduct{tag:"ArrayLit",fields:[]any{x.Length,x.MemberType,x.Elems},kind:3},true}
    case *PureClosureCall:
        if x!=nil{return scopedCGExprProduct{tag:"PureClosureCall",fields:[]any{x.Closure,x.Args,x.Spec,x.Typ},kind:3},true}
    case *ClosureImplements:
        if x!=nil{return scopedCGExprProduct{tag:"ClosureImplements",fields:[]any{x.Closure,x.Spec},kind:3},true}
    case *MethodObject:
        if x!=nil{return scopedCGExprProduct{tag:"MethodObject",fields:[]any{x.Recv,x.Meth,x.Typ},kind:3},true}
    case *Slice:
        if x!=nil{return scopedCGExprProduct{tag:"Slice",fields:[]any{x.Base,x.Low,x.High,x.Max,x.BaseUnderlyingType},kind:3},true}
    case *Tuple:
        if x!=nil{return scopedCGExprProduct{tag:"Tuple",fields:[]any{x.Args},kind:3},true}
    case *PredicateConstructor:
        if x!=nil{return scopedCGExprProduct{tag:"PredicateConstructor",fields:[]any{x.Proxy,x.ProxyT,x.Args},kind:3},true}
    case *Conditional:
        if x!=nil{return scopedCGExprProduct{tag:"Conditional",fields:[]any{x.Cond,x.Thn,x.Els,x.Typ},kind:3},true}
    case *TypeAssertion:
        if x!=nil{return scopedCGExprProduct{tag:"TypeAssertion",fields:[]any{x.Exp,x.Arg},kind:3},true}
    case *TypeOf:
        if x!=nil{return scopedCGExprProduct{tag:"TypeOf",fields:[]any{x.Exp},kind:3},true}
    case *PureMethodCall:
        if x!=nil{args,known:=sourceLiteralExprProduct(x.sourceCallArgs,x,x.Args);if !known{return scopedCGExprProduct{},false};return scopedCGExprProduct{tag:"PureMethodCall",fields:[]any{x.Recv,x.Meth,args,x.Typ,x.Reveal},kind:3},true}
    case *EqCmp:
        if x!=nil{return scopedCGExprProduct{tag:"EqCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PointerTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"PointerTExpr",fields:[]any{x.Elems},kind:3},true}
    case *DefinedTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"DefinedTExpr",fields:[]any{x.Name},kind:3},true}
    case *BoolTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"BoolTExpr",fields:[]any{},kind:3},true}
    case *StringTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"StringTExpr",fields:[]any{},kind:3},true}
    case *Float32TExpr:
        if x!=nil{return scopedCGExprProduct{tag:"Float32TExpr",fields:[]any{},kind:3},true}
    case *Float64TExpr:
        if x!=nil{return scopedCGExprProduct{tag:"Float64TExpr",fields:[]any{},kind:3},true}
    case *IntTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"IntTExpr",fields:[]any{x.Kind},kind:3},true}
    case *StructTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"StructTExpr",fields:[]any{x.Fields},kind:3},true}
    case *ArrayTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"ArrayTExpr",fields:[]any{x.Length,x.Elems},kind:3},true}
    case *SliceTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"SliceTExpr",fields:[]any{x.Elems},kind:3},true}
    case *MapTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"MapTExpr",fields:[]any{x.Keys,x.Elems},kind:3},true}
    case *PermTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"PermTExpr",fields:[]any{},kind:3},true}
    case *SequenceTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"SequenceTExpr",fields:[]any{x.Elems},kind:3},true}
    case *SetTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"SetTExpr",fields:[]any{x.Elems},kind:3},true}
    case *MultisetTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"MultisetTExpr",fields:[]any{x.Elems},kind:3},true}
    case *MathMapTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"MathMapTExpr",fields:[]any{x.Keys,x.Elems},kind:3},true}
    case *OptionTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"OptionTExpr",fields:[]any{x.Elems},kind:3},true}
    case *TupleTExpr:
        if x!=nil{return scopedCGExprProduct{tag:"TupleTExpr",fields:[]any{x.Elems},kind:3},true}
    case *UneqCmp:
        if x!=nil{return scopedCGExprProduct{tag:"UneqCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *GhostEqCmp:
        if x!=nil{return scopedCGExprProduct{tag:"GhostEqCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *GhostUneqCmp:
        if x!=nil{return scopedCGExprProduct{tag:"GhostUneqCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *LessCmp:
        if x!=nil{return scopedCGExprProduct{tag:"LessCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *AtMostCmp:
        if x!=nil{return scopedCGExprProduct{tag:"AtMostCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *GreaterCmp:
        if x!=nil{return scopedCGExprProduct{tag:"GreaterCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *AtLeastCmp:
        if x!=nil{return scopedCGExprProduct{tag:"AtLeastCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *And:
        if x!=nil{return scopedCGExprProduct{tag:"And",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Or:
        if x!=nil{return scopedCGExprProduct{tag:"Or",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermLtCmp:
        if x!=nil{return scopedCGExprProduct{tag:"PermLtCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermLeCmp:
        if x!=nil{return scopedCGExprProduct{tag:"PermLeCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermGtCmp:
        if x!=nil{return scopedCGExprProduct{tag:"PermGtCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermGeCmp:
        if x!=nil{return scopedCGExprProduct{tag:"PermGeCmp",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Add:
        if x!=nil{return scopedCGExprProduct{tag:"Add",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Sub:
        if x!=nil{return scopedCGExprProduct{tag:"Sub",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Mul:
        if x!=nil{return scopedCGExprProduct{tag:"Mul",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Mod:
        if x!=nil{return scopedCGExprProduct{tag:"Mod",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Div:
        if x!=nil{return scopedCGExprProduct{tag:"Div",fields:[]any{x.Left,x.Right},kind:3},true}
    case *BitAnd:
        if x!=nil{return scopedCGExprProduct{tag:"BitAnd",fields:[]any{x.Left,x.Right},kind:3},true}
    case *BitOr:
        if x!=nil{return scopedCGExprProduct{tag:"BitOr",fields:[]any{x.Left,x.Right},kind:3},true}
    case *BitXor:
        if x!=nil{return scopedCGExprProduct{tag:"BitXor",fields:[]any{x.Left,x.Right},kind:3},true}
    case *BitClear:
        if x!=nil{return scopedCGExprProduct{tag:"BitClear",fields:[]any{x.Left,x.Right},kind:3},true}
    case *FractionalPerm:
        if x!=nil{return scopedCGExprProduct{tag:"FractionalPerm",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermAdd:
        if x!=nil{return scopedCGExprProduct{tag:"PermAdd",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermSub:
        if x!=nil{return scopedCGExprProduct{tag:"PermSub",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermMul:
        if x!=nil{return scopedCGExprProduct{tag:"PermMul",fields:[]any{x.Left,x.Right},kind:3},true}
    case *PermDiv:
        if x!=nil{return scopedCGExprProduct{tag:"PermDiv",fields:[]any{x.Left,x.Right},kind:3},true}
    case *ShiftLeft:
        if x!=nil{return scopedCGExprProduct{tag:"ShiftLeft",fields:[]any{x.Left,x.Right},kind:3},true}
    case *ShiftRight:
        if x!=nil{return scopedCGExprProduct{tag:"ShiftRight",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Multiplicity:
        if x!=nil{return scopedCGExprProduct{tag:"Multiplicity",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Subset:
        if x!=nil{return scopedCGExprProduct{tag:"Subset",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Contains:
        if x!=nil{return scopedCGExprProduct{tag:"Contains",fields:[]any{x.Left,x.Right},kind:3},true}
    case *SequenceAppend:
        if x!=nil{return scopedCGExprProduct{tag:"SequenceAppend",fields:[]any{x.Left,x.Right,x.Typ},kind:3},true}
    case *Union:
        if x!=nil{return scopedCGExprProduct{tag:"Union",fields:[]any{x.Left,x.Right,x.Typ},kind:3},true}
    case *Intersection:
        if x!=nil{return scopedCGExprProduct{tag:"Intersection",fields:[]any{x.Left,x.Right,x.Typ},kind:3},true}
    case *SetMinus:
        if x!=nil{return scopedCGExprProduct{tag:"SetMinus",fields:[]any{x.Left,x.Right,x.Typ},kind:3},true}
    case *Negation:
        if x!=nil{return scopedCGExprProduct{tag:"Negation",fields:[]any{x.Operand},kind:3},true}
    case *BitNeg:
        if x!=nil{return scopedCGExprProduct{tag:"BitNeg",fields:[]any{x.Op},kind:3},true}
    case *PermMinus:
        if x!=nil{return scopedCGExprProduct{tag:"PermMinus",fields:[]any{x.Exp},kind:3},true}
    case *PureForall:
        if x!=nil{
            var vars,triggers any=x.Vars,x.Triggers
            if x.ScopedSourceQuantifierMarked(){f,known:=x.ScopedSourceQuantifierFields();if !known{return scopedCGExprProduct{},false};vars,triggers=f.Vars,f.Triggers}
            return scopedCGExprProduct{tag:"PureForall",fields:[]any{vars,triggers,x.Body},kind:3},true
        }
    case *Exists:
        if x!=nil{
            var vars,triggers any=x.Vars,x.Triggers
            if x.ScopedSourceQuantifierMarked(){f,known:=x.ScopedSourceQuantifierFields();if !known{return scopedCGExprProduct{},false};vars,triggers=f.Vars,f.Triggers}
            return scopedCGExprProduct{tag:"Exists",fields:[]any{vars,triggers,x.Body},kind:3},true
        }
    case *PureLet:
        if x!=nil{return scopedCGExprProduct{tag:"PureLet",fields:[]any{x.Left,x.Right,x.In},kind:3},true}
    case *Old:
        if x!=nil{return scopedCGExprProduct{tag:"Old",fields:[]any{x.Operand},kind:3},true}
    case *ToInterface:
        if x!=nil{return scopedCGExprProduct{tag:"ToInterface",fields:[]any{x.Exp,x.Typ},kind:3},true}
    case *PureFunctionCall:
        if x!=nil{args,known:=sourceLiteralExprProduct(x.sourceCallArgs,x,x.Args);if !known{return scopedCGExprProduct{},false};return scopedCGExprProduct{tag:"PureFunctionCall",fields:[]any{x.Func,args,x.Typ,x.Reveal},kind:3},true}
    case *DomainFunctionCall:
        if x!=nil{args,known:=sourceLiteralExprProduct(x.sourceCallArgs,x,x.Args);if !known{return scopedCGExprProduct{},false};return scopedCGExprProduct{tag:"DomainFunctionCall",fields:[]any{x.Func,args,x.Typ},kind:3},true}
    case *Conversion:
        if x!=nil{return scopedCGExprProduct{tag:"Conversion",fields:[]any{x.NewType,x.Expr},kind:3},true}
    case *ClosureObject:
        if x!=nil{return scopedCGExprProduct{tag:"ClosureObject",fields:[]any{x.Func,x.Typ},kind:3},true}
    case *FunctionObject:
        if x!=nil{return scopedCGExprProduct{tag:"FunctionObject",fields:[]any{x.Func,x.Typ},kind:3},true}
    case *OptionNone:
        if x!=nil{return scopedCGExprProduct{tag:"OptionNone",fields:[]any{x.Elem},kind:3},true}
    case *OptionSome:
        if x!=nil{return scopedCGExprProduct{tag:"OptionSome",fields:[]any{x.Exp},kind:3},true}
    case *OptionGet:
        if x!=nil{return scopedCGExprProduct{tag:"OptionGet",fields:[]any{x.Exp},kind:3},true}
    case *Length:
        if x!=nil{return scopedCGExprProduct{tag:"Length",fields:[]any{x.Exp},kind:3},true}
    case *Capacity:
        if x!=nil{return scopedCGExprProduct{tag:"Capacity",fields:[]any{x.Exp},kind:3},true}
    case *IndexedExp:
        if x!=nil{return scopedCGExprProduct{tag:"IndexedExp",fields:[]any{x.Base,x.Index,x.BaseUnderlyingType},kind:3},true}
    case *ArrayUpdate:
        if x!=nil{return scopedCGExprProduct{tag:"ArrayUpdate",fields:[]any{x.Base,x.Left,x.Right},kind:3},true}
    case *RangeSequence:
        if x!=nil{return scopedCGExprProduct{tag:"RangeSequence",fields:[]any{x.Low,x.High},kind:3},true}
    case *GhostCollectionUpdate:
        if x!=nil{return scopedCGExprProduct{tag:"GhostCollectionUpdate",fields:[]any{x.Base,x.Left,x.Right,x.BaseUnderlyingType},kind:3},true}
    case *SequenceDrop:
        if x!=nil{return scopedCGExprProduct{tag:"SequenceDrop",fields:[]any{x.Left,x.Right},kind:3},true}
    case *SequenceTake:
        if x!=nil{return scopedCGExprProduct{tag:"SequenceTake",fields:[]any{x.Left,x.Right},kind:3},true}
    case *SequenceConversion:
        if x!=nil{return scopedCGExprProduct{tag:"SequenceConversion",fields:[]any{x.Expr},kind:3},true}
    case *SetLit:
        if x!=nil{
            v,known:=sourceLiteralExprProduct(x.sourceLiteralExprs,x,x.Exprs)
            if !known{return scopedCGExprProduct{},false}
            return scopedCGExprProduct{tag:"SetLit",fields:[]any{x.MemberType,v},kind:3},true
        }
    case *SetConversion:
        if x!=nil{return scopedCGExprProduct{tag:"SetConversion",fields:[]any{x.Expr},kind:3},true}
    case *MultisetLit:
        if x!=nil{
            v,known:=sourceLiteralExprProduct(x.sourceLiteralExprs,x,x.Exprs)
            if !known{return scopedCGExprProduct{},false}
            return scopedCGExprProduct{tag:"MultisetLit",fields:[]any{x.MemberType,v},kind:3},true
        }
    case *MultisetConversion:
        if x!=nil{return scopedCGExprProduct{tag:"MultisetConversion",fields:[]any{x.Expr},kind:3},true}
    case *MathMapLit:
        if x!=nil{
            v,known:=sourceLiteralMapProduct(x.sourceLiteralMapEntries,x,x.Entries);if !known{return scopedCGExprProduct{},false}
            return scopedCGExprProduct{tag:"MathMapLit",fields:[]any{x.Keys,x.Values,v},kind:3},true
        }
    case *MapKeys:
        if x!=nil{return scopedCGExprProduct{tag:"MapKeys",fields:[]any{x.Exp,x.ExpUnderlyingType},kind:3},true}
    case *MapValues:
        if x!=nil{return scopedCGExprProduct{tag:"MapValues",fields:[]any{x.Exp,x.ExpUnderlyingType},kind:3},true}
    case *MapConversion:
        if x!=nil{return scopedCGExprProduct{tag:"MapConversion",fields:[]any{x.Expr},kind:3},true}
    case *Deref:
        if x!=nil{return scopedCGExprProduct{tag:"Deref",fields:[]any{x.Exp,x.UnderlyingTypeExpr},kind:3},true}
    case *FieldRef:
        if x!=nil{return scopedCGExprProduct{tag:"FieldRef",fields:[]any{x.Recv,x.Field},kind:3},true}
    case *StructUpdate:
        if x!=nil{return scopedCGExprProduct{tag:"StructUpdate",fields:[]any{x.Base,x.Field,x.NewVal},kind:3},true}
    case *AdtDestructor:
        if x!=nil{return scopedCGExprProduct{tag:"AdtDestructor",fields:[]any{x.Base,x.Field},kind:3},true}
    case *AdtDiscriminator:
        if x!=nil{return scopedCGExprProduct{tag:"AdtDiscriminator",fields:[]any{x.Base,x.Clause},kind:3},true}
    case *StructLit:
        if x!=nil{
            v,known:=sourceLiteralExprProduct(x.sourceLiteralExprs,x,x.Args)
            if !known{return scopedCGExprProduct{},false}
            return scopedCGExprProduct{tag:"StructLit",fields:[]any{x.Typ,v},kind:3},true
        }
    case *AdtConstructorLit:
        if x!=nil{
            v,known:=sourceLiteralExprProduct(x.sourceLiteralExprs,x,x.Args)
            if !known{return scopedCGExprProduct{},false}
            return scopedCGExprProduct{tag:"AdtConstructorLit",fields:[]any{x.Typ,x.Clause,v},kind:3},true
        }
    case *LabeledOld:
        if x!=nil{return scopedCGExprProduct{tag:"LabeledOld",fields:[]any{x.Label,x.Operand},kind:3},true}
    case *FunctionLit:
        if x!=nil{
            if x.ScopedSourceImpureMarked(){
                f,captured,known:=x.ScopedSourceImpureFunctionLitFields();if !known{return scopedCGExprProduct{},false}
                return scopedCGExprProduct{tag:"FunctionLit",fields:[]any{x.Name,f.Args,captured,f.Results,f.Pres,f.Posts,f.Termination,f.Annotations,f.Body},kind:3},true
            }
            return scopedCGExprProduct{tag:"FunctionLit",fields:[]any{x.Name,x.Args,x.Captured,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body},kind:3},true
        }
    case *PureFunctionLit:
        if x!=nil{
            if x.ScopedSourcePureMarked(){
                f,captured,known:=x.ScopedSourcePureFunctionLitFields();if !known{return scopedCGExprProduct{},false}
                return scopedCGExprProduct{tag:"PureFunctionLit",fields:[]any{x.Name,f.Args,captured,f.Results,f.Pres,f.Posts,f.Termination,f.Annotations,f.Body},kind:3},true
            }
            return scopedCGExprProduct{tag:"PureFunctionLit",fields:[]any{x.Name,x.Args,x.Captured,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body},kind:3},true
        }
    case *PatternMatchExp:
        if x!=nil{return scopedCGExprProduct{tag:"PatternMatchExp",fields:[]any{x.Exp,x.Typ,x.Cases,x.Default},kind:3},true}
    case *Unfolding:
        if x!=nil{return scopedCGExprProduct{tag:"Unfolding",fields:[]any{x.Acc,x.In},kind:3},true}
    case *CurrentPerm:
        if x!=nil{return scopedCGExprProduct{tag:"CurrentPerm",fields:[]any{x.Acc},kind:3},true}
    case *Ref:
        if x!=nil{return scopedCGExprProduct{tag:"Ref",fields:[]any{x.Ref,x.Typ},kind:3},true}
    case *Asserting:
        if x!=nil{return scopedCGExprProduct{tag:"Asserting",fields:[]any{x.Assertion,x.In},kind:3},true}
    case *Receive:
        if x!=nil{return scopedCGExprProduct{tag:"Receive",fields:[]any{x.Channel,x.RecvChannel,x.RecvGivenPerm,x.RecvGotPerm},kind:3},true}
    case *Low:
        if x!=nil{return scopedCGExprProduct{tag:"Low",fields:[]any{x.Exp},kind:3},true}
    case *LowContext:
        if x!=nil{return scopedCGExprProduct{tag:"LowContext",fields:[]any{},kind:3},true}
    case *Rel:
        if x!=nil{return scopedCGExprProduct{tag:"Rel",fields:[]any{x.Exp,x.Lit},kind:3},true}
    case *IsComparableType:
        if x!=nil{return scopedCGExprProduct{tag:"IsComparableType",fields:[]any{x.Exp},kind:3},true}
    case *IsComparableInterface:
        if x!=nil{return scopedCGExprProduct{tag:"IsComparableInterface",fields:[]any{x.Exp},kind:3},true}
    case *IsBehaviouralSubtype:
        if x!=nil{return scopedCGExprProduct{tag:"IsBehaviouralSubtype",fields:[]any{x.Subtype,x.Supertype},kind:3},true}
    }
    return scopedCGExprProduct{},false
}

// Source equality is first-list product equality, not display/type keys.
// In this admitted domain all expression receivers are retained pointers.
// Unknown nested Exprs are technical unknown, not inequality.
func ScopedCGExprEqual(a,b Expr)(bool,bool){
    l,lk:=scopedCGExprShape(a);r,rk:=scopedCGExprShape(b)
    if !lk||!rk{return false,false}
    if a==b{return true,true}
    if l.kind!=r.kind||l.tag!=r.tag{return false,true}
    switch l.kind{
    case 1:return ScopedSourceInternalVarEqual(a.(Var),b.(Var))
    case 2:return ScopedSourceScalarExprEqual(a,b)
    }
    end:=len(l.fields)
    if l.tag=="PureFunctionLit"&&a.(*PureFunctionLit).ScopedSourcePureMarked()!=b.(*PureFunctionLit).ScopedSourcePureMarked(){return false,false}
    switch x:=a.(type){
    case *PureMethodCall:if x.ScopedSourceCallArgsMarked()!=b.(*PureMethodCall).ScopedSourceCallArgsMarked(){return false,false}
    case *PureFunctionCall:if x.ScopedSourceCallArgsMarked()!=b.(*PureFunctionCall).ScopedSourceCallArgsMarked(){return false,false}
    case *DomainFunctionCall:if x.ScopedSourceCallArgsMarked()!=b.(*DomainFunctionCall).ScopedSourceCallArgsMarked(){return false,false}
    }
    if l.tag=="PureMethodCall"||l.tag=="PureFunctionCall"{
        // Scala generated case-class equals checks primitive reveal before
        // reference fields; product hash retains declaration order.
        end--
        same,known:=scopedCGExprFieldEqual(l.fields[end],r.fields[end])
        if !known||!same{return same,known}
    }
    for i,v:=range l.fields[:end]{
        same,known:=scopedCGExprFieldEqual(v,r.fields[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func ScopedCGExprSame(a,b Expr)(bool,bool){
    if _,ok:=scopedCGExprShape(a);!ok{return false,false}
    if _,ok:=scopedCGExprShape(b);!ok{return false,false}
    return a==b,true
}

func scopedCGExprFieldEqual(a,b any)(bool,bool){
    switch x:=a.(type){
    case Expr:
        y,ok:=b.(Expr);if !ok{return false,true}
        return ScopedCGExprEqual(x,y)
    case Proxy:
        // Actual named Method/Function/DomainFunc/FunctionLit proxy fields.
        y,ok:=b.(Proxy);if !ok{return false,true}
        return ScopedSourceInternalProxyEqual(x,y)
    case reporting.ParserInfo:
        y,ok:=b.(reporting.ParserInfo);if !ok{return false,true}
        return reporting.ScopedSourceParserInfoEqual(x,y)
    case SourceIndexedExprMap:
        y,ok:=b.(SourceIndexedExprMap);if !ok{return false,true}
        return ScopedSourceIndexedExprMapEqual(x,y)
    case []ExprOpt:
        y,ok:=b.([]ExprOpt);if !ok||len(x)!=len(y){return false,true}
        for i,e:=range x{
            same,known:=scopedCGExprOptionEqual(e,y[i])
            if !known||!same{return same,known}
        }
        return true,true
    case SourceDesugarResultVector[Expr]:
        y,ok:=b.(SourceDesugarResultVector[Expr]);if !ok{return false,false}
        return sourceLiteralExprVectorEqual(x,y)
    case []Expr:
        if _,marked:=b.(SourceDesugarResultVector[Expr]);marked{return false,false}
        y,ok:=b.([]Expr);if !ok||len(x)!=len(y){return false,true}
        for i,e:=range x{
            same,known:=ScopedCGExprEqual(e,y[i])
            if !known||!same{return same,known}
        }
        return true,true
    case []struct{ F0 string; F1 Expr; F2 bool }:
        // Exact StructTExpr Vector[(String,Expr,Boolean)] projection.
        y,ok:=b.([]struct{ F0 string; F1 Expr; F2 bool })
        if !ok||len(x)!=len(y){return false,true}
        for i,f:=range x{
            g:=y[i]
            same,known:=scopedSourceTypeComponentEqual(f.F0,g.F0)
            if !known||!same{return same,known}
            same,known=ScopedCGExprEqual(f.F1,g.F1)
            if !known||!same{return same,known}
            if f.F2!=g.F2{return false,true}
        }
        return true,true
    case SourceDesugarResultVector[*BoundVar]:
        y,ok:=b.(SourceDesugarResultVector[*BoundVar]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*BoundVar:
        if _,marked:=b.(SourceDesugarResultVector[*BoundVar]);marked{return false,false}
        y,ok:=b.([]*BoundVar);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[*Trigger]:
        y,ok:=b.(SourceDesugarResultVector[*Trigger]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*Trigger:
        if _,marked:=b.(SourceDesugarResultVector[*Trigger]);marked{return false,false}
        y,ok:=b.([]*Trigger);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[*SourceLiteralMapEntry]:
        y,ok:=b.(SourceDesugarResultVector[*SourceLiteralMapEntry]);if !ok{return false,false}
        return sourceLiteralMapVectorEqual(x,y)
    case []struct{ F0 Expr; F1 Expr }:
        if _,marked:=b.(SourceDesugarResultVector[*SourceLiteralMapEntry]);marked{return false,false}
        // MathMapLit.entries is an ordered Seq of Tuple2, never a Map.
        y,ok:=b.([]struct{ F0 Expr; F1 Expr });if !ok||len(x)!=len(y){return false,true}
        for i,p:=range x{
            q:=y[i]
            same,known:=ScopedCGExprEqual(p.F0,q.F0)
            if !known||!same{return same,known}
            same,known=ScopedCGExprEqual(p.F1,q.F1)
            if !known||!same{return same,known}
        }
        return true,true
    case SourceDesugarResultVector[*SourceCapturedAliasEntry]:
        y,ok:=b.(SourceDesugarResultVector[*SourceCapturedAliasEntry]);if !ok{return false,false}
        return sourceCapturedAliasVectorEqual(x,y)
    case []struct{ F0 Expr; F1 *ParameterIn }:
        if _,marked:=b.(SourceDesugarResultVector[*SourceCapturedAliasEntry]);marked{return false,false}
        // Actual closure captured Vector[(Expr, Parameter.In)].
        y,ok:=b.([]struct{ F0 Expr; F1 *ParameterIn });if !ok||len(x)!=len(y){return false,true}
        for i,p:=range x{
            q:=y[i]
            same,known:=ScopedCGExprEqual(p.F0,q.F0)
            if !known||!same{return same,known}
            same,known=ScopedSourceParameterInEqual(p.F1,q.F1)
            if !known||!same{return same,known}
        }
        return true,true
    case SourceDesugarResultVector[*ParameterIn],SourceDesugarResultVector[*ParameterOut],
        SourceDesugarResultVector[Assertion],SourceDesugarResultVector[TerminationMeasure],
        SourceDesugarResultVector[*util.BackendAnnotation],frontend.SourceAstOption[*MethodBody],frontend.SourceAstOption[Expr],
        []*ParameterIn, []*ParameterOut, []Assertion, []TerminationMeasure, []*util.BackendAnnotation, *MethodBody, ExprOpt:
        // Same exact first-list structural fields as source Function and
        // Method products, including their source Option wrappers.
        return scopedCGMethodFieldEqual(a,b)
    case []*PatternMatchCaseExp:
        y,ok:=b.([]*PatternMatchCaseExp);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case Assertion, Addressable, *AccessiblePredicate, *ClosureSpec:
        // Actual retained Node fields of Asserting/Unfolding, Ref and
        // CurrentPerm and actual retained ClosureSpec. Field products remain handled by the Type law.
        y,ok:=b.(Node);if !ok{return false,true}
        return ScopedCGNodeEqual(a.(Node),y)
    default:
        // Remaining exact fields are String, Boolean, Type, BigInt and
        // IntegerKind; the existing typed source law handles those only.
        return scopedSourceTypeComponentEqual(a,b)
    }
}

func ScopedCGExprHash(e Expr)(uint32,bool){
    p,ok:=scopedCGExprShape(e)
    if !ok{return 0,false}
    switch p.kind{
    case 1:return ScopedSourceInternalVarHash(e.(Var))
    case 2:return ScopedSourceScalarExprHash(e)
    }
    hashes:=make([]uint32,0,len(p.fields))
    for _,f:=range p.fields{
        h,known:=scopedCGExprFieldHash(f)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(p.tag,hashes...)
}

func scopedCGExprFieldHash(v any)(uint32,bool){
    switch x:=v.(type){
    case Expr:return ScopedCGExprHash(x)
    case Proxy:return ScopedSourceInternalProxyHash(x)
    case reporting.ParserInfo:return reporting.ScopedSourceParserInfoHash(x)
    case SourceIndexedExprMap:return ScopedSourceIndexedExprMapHash(x)
    case []ExprOpt:
        hashes:=make([]uint32,0,len(x))
        for _,e:=range x{
            h,known:=scopedCGExprOptionHash(e)
            if !known{return 0,false}
            hashes=append(hashes,h)
        }
        return util.ScalaVectorValueHash(hashes),true
    case SourceDesugarResultVector[Expr]:
        return sourceLiteralExprVectorHash(x)
    case []Expr:
        hashes:=make([]uint32,0,len(x))
        for _,e:=range x{
            h,known:=ScopedCGExprHash(e)
            if !known{return 0,false}
            hashes=append(hashes,h)
        }
        return util.ScalaVectorValueHash(hashes),true
    case []struct{ F0 string; F1 Expr; F2 bool }:
        hashes:=make([]uint32,0,len(x))
        for _,f:=range x{
            name,ok:=util.ScalaUTF16StringHash(f.F0)
            if !ok{return 0,false}
            expr,ok:=ScopedCGExprHash(f.F1)
            if !ok{return 0,false}
            ghost,ok:=scopedSourceTypeComponentHash(f.F2)
            if !ok{return 0,false}
            // Tuple3 uses the source product law; no erased Tuple identity
            // or JVM Vector occurrence identity is inferred from Go values.
            h,ok:=util.ScalaCaseClassValueHash("Tuple3",name,expr,ghost)
            if !ok{return 0,false}
            hashes=append(hashes,h)
        }
        return util.ScalaVectorValueHash(hashes),true
    case SourceDesugarResultVector[*BoundVar]:return sourceWriterNodeVectorHash(x)
    case []*BoundVar:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*Trigger]:return sourceWriterNodeVectorHash(x)
    case []*Trigger:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*SourceLiteralMapEntry]:
        return sourceLiteralMapVectorHash(x)
    case []struct{ F0 Expr; F1 Expr }:
        hashes:=make([]uint32,0,len(x))
        for _,p:=range x{
            key,ok:=ScopedCGExprHash(p.F0);if !ok{return 0,false}
            value,ok:=ScopedCGExprHash(p.F1);if !ok{return 0,false}
            h,ok:=util.ScalaCaseClassValueHash("Tuple2",key,value)
            if !ok{return 0,false}
            hashes=append(hashes,h)
        }
        // Source Seq structural value hash (same indexed/progression law).
        return util.ScalaVectorValueHash(hashes),true
    case SourceDesugarResultVector[*SourceCapturedAliasEntry]:
        return sourceCapturedAliasVectorHash(x)
    case []struct{ F0 Expr; F1 *ParameterIn }:
        hashes:=make([]uint32,0,len(x))
        for _,p:=range x{
            expr,ok:=ScopedCGExprHash(p.F0);if !ok{return 0,false}
            param,ok:=ScopedSourceParameterInHash(p.F1);if !ok{return 0,false}
            h,ok:=util.ScalaCaseClassValueHash("Tuple2",expr,param)
            if !ok{return 0,false}
            hashes=append(hashes,h)
        }
        return util.ScalaVectorValueHash(hashes),true
    case SourceDesugarResultVector[*ParameterIn],SourceDesugarResultVector[*ParameterOut],
        SourceDesugarResultVector[Assertion],SourceDesugarResultVector[TerminationMeasure],
        SourceDesugarResultVector[*util.BackendAnnotation],frontend.SourceAstOption[*MethodBody],frontend.SourceAstOption[Expr],
        []*ParameterIn, []*ParameterOut, []Assertion, []TerminationMeasure, []*util.BackendAnnotation, *MethodBody, ExprOpt:
        return scopedCGMethodFieldHash(v)
    case []*PatternMatchCaseExp:return scopedCGNodeVectorHash(x)
    case Assertion,Addressable,*AccessiblePredicate,*ClosureSpec:return ScopedCGNodeHash(v.(Node))
    default:return scopedSourceTypeComponentHash(v)
    }
}
