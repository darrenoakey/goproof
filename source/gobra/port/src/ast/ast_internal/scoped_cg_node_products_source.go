// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:332–357,376,428,438,442,535–589,613,
// 634,730. Actual generated statement and measured contract products.
// No general Node structural fallback or source occurrence inference.
package internal

import (
    "hash/maphash"
    "gobra-direct/ast/frontend"
    "gobra-direct/util"
)

type scopedCGNodeProduct struct {
    tag string
    kind uint8 // 1 Expr, 2 Proxy, 3 named Node, 4 Assignee, 5 Addressable, 6 Member, 7 Member child, 8 Field
    fields []any
}

func scopedCGNodeShape(n Node)(scopedCGNodeProduct,bool){
    if e,ok:=n.(Expr);ok{
        if p,known:=scopedCGExprShape(e);known{return scopedCGNodeProduct{tag:p.tag,kind:1},true}
        return scopedCGNodeProduct{},false
    }
    if p,ok:=n.(Proxy);ok{
        if v,known:=scopedSourceProxyProduct(p);known{return scopedCGNodeProduct{tag:v.tag,kind:2},true}
        return scopedCGNodeProduct{},false
    }
    if m,ok:=n.(Member);ok{
        if p,known:=scopedCGMemberShape(m);known{return scopedCGNodeProduct{tag:p.tag,kind:6},true}
        return scopedCGNodeProduct{},false
    }
    if tag,_,known:=scopedCGMemberChildShape(n);known{return scopedCGNodeProduct{tag:tag,kind:7},true}
    if f,ok:=n.(*Field);ok{
        if f!=nil{return scopedCGNodeProduct{tag:"Field",kind:8},true}
        return scopedCGNodeProduct{},false
    }
    switch x:=n.(type){
    case *Program:
        if x!=nil{
            if x.ScopedSourceProgramMarked(){
                f,known:=x.ScopedSourceProgramFields();if !known{return scopedCGNodeProduct{},false}
                return scopedCGNodeProduct{tag:"Program",fields:[]any{f.Types,f.Members,x.Table},kind:3},true
            }
            return scopedCGNodeProduct{tag:"Program",fields:[]any{x.Types,x.Members,x.Table},kind:3},true
        }
    case *NewSliceLit:
        if x!=nil{return scopedCGNodeProduct{tag:"NewSliceLit",fields:[]any{x.Target,x.MemberType,x.Elems},kind:3},true}
    case *ClosureCall:
        if x!=nil{return scopedCGNodeProduct{tag:"ClosureCall",fields:[]any{x.Targets,x.Closure,x.Args,x.Spec},kind:3},true}
    case *GoClosureCall:
        if x!=nil{return scopedCGNodeProduct{tag:"GoClosureCall",fields:[]any{x.Closure,x.Args,x.Spec},kind:3},true}
    case *ClosureSpec:
        if x!=nil{return scopedCGNodeProduct{tag:"ClosureSpec",fields:[]any{x.Func,x.Params},kind:3},true}
    case *SpecImplementationProof:
        if x!=nil{return scopedCGNodeProduct{tag:"SpecImplementationProof",fields:[]any{x.Closure,x.Spec,x.Body,x.Pres,x.Posts},kind:3},true}
    case *MethodBody:
        if x!=nil{
            if sourceWriterMethodBodyMarked(x){
                if x.sourceWriterDecls==nil||x.sourceWriterPost==nil||!sourceWriterMethodBodySeqnKnown(x){return scopedCGNodeProduct{},false}
                decls,known:=sourceWriterNodeVector(x.sourceWriterDecls,x,x.Decls);if !known{return scopedCGNodeProduct{},false}
                post,known:=sourceWriterNodeVector(x.sourceWriterPost,x,x.Postprocessing);if !known{return scopedCGNodeProduct{},false}
                return scopedCGNodeProduct{tag:"MethodBody",fields:[]any{decls,x.Seqn,post},kind:3},true
            }
            return scopedCGNodeProduct{tag:"MethodBody",fields:[]any{x.Decls,x.Seqn,x.Postprocessing},kind:3},true
        }
    case *MethodBodySeqn:
        if x!=nil{
            stmts,known:=sourceWriterNodeVectorProduct(x.sourceWriterStmts,x,x.Stmts);if !known{return scopedCGNodeProduct{},false}
            return scopedCGNodeProduct{tag:"MethodBodySeqn",fields:[]any{stmts},kind:3},true
        }
    case *Block:
        if x!=nil{
            if (x.sourceWriterDecls==nil)!=(x.sourceWriterStmts==nil){return scopedCGNodeProduct{},false}
            decls,known:=sourceWriterNodeVectorProduct(x.sourceWriterDecls,x,x.Decls);if !known{return scopedCGNodeProduct{},false}
            stmts,known:=sourceWriterNodeVectorProduct(x.sourceWriterStmts,x,x.Stmts);if !known{return scopedCGNodeProduct{},false}
            return scopedCGNodeProduct{tag:"Block",fields:[]any{decls,stmts},kind:3},true
        }
    case *Seqn:
        if x!=nil{
            stmts,known:=sourceWriterNodeVectorProduct(x.sourceWriterStmts,x,x.Stmts);if !known{return scopedCGNodeProduct{},false}
            return scopedCGNodeProduct{tag:"Seqn",fields:[]any{stmts},kind:3},true
        }
    case *If:
        if x!=nil{return scopedCGNodeProduct{tag:"If",fields:[]any{x.Cond,x.Thn,x.Els},kind:3},true}
    case *MethodCall:
        if x!=nil{
            if x.ScopedSourceCallVectorsMarked(){
                targets,args,known:=x.ScopedSourceCallVectors();if !known{return scopedCGNodeProduct{},false}
                return scopedCGNodeProduct{tag:"MethodCall",fields:[]any{targets,x.Recv,x.Meth,args},kind:3},true
            }
            return scopedCGNodeProduct{tag:"MethodCall",fields:[]any{x.Targets,x.Recv,x.Meth,x.Args},kind:3},true
        }
    case *Return:
        if x!=nil{return scopedCGNodeProduct{tag:"Return",fields:[]any{},kind:3},true}
    case *Assume:
        if x!=nil{return scopedCGNodeProduct{tag:"Assume",fields:[]any{x.Ass},kind:3},true}
    case *SepAnd:
        if x!=nil{return scopedCGNodeProduct{tag:"SepAnd",fields:[]any{x.Left,x.Right},kind:3},true}
    case *ExprAssertion:
        if x!=nil{return scopedCGNodeProduct{tag:"ExprAssertion",fields:[]any{x.Exp},kind:3},true}
    case *Implication:
        if x!=nil{return scopedCGNodeProduct{tag:"Implication",fields:[]any{x.Left,x.Right},kind:3},true}
    case *Access:
        if x!=nil{return scopedCGNodeProduct{tag:"Access",fields:[]any{x.E,x.P},kind:3},true}
    case *Let:
        if x!=nil{return scopedCGNodeProduct{tag:"Let",fields:[]any{x.Left,x.Right,x.In},kind:3},true}
    case *MagicWand:
        if x!=nil{return scopedCGNodeProduct{tag:"MagicWand",fields:[]any{x.Left,x.Right},kind:3},true}
    case *ItfMethodWildcardMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return sourceTerminationMeasureProduct(x,"ItfMethodWildcardMeasure")}
        if x!=nil{return scopedCGNodeProduct{tag:"ItfMethodWildcardMeasure",fields:[]any{x.Cond},kind:3},true}
    case *NonItfMethodWildcardMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return sourceTerminationMeasureProduct(x,"NonItfMethodWildcardMeasure")}
        if x!=nil{return scopedCGNodeProduct{tag:"NonItfMethodWildcardMeasure",fields:[]any{x.Cond},kind:3},true}
    case *ItfTupleTerminationMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return sourceTerminationMeasureProduct(x,"ItfTupleTerminationMeasure")}
        if x!=nil{return scopedCGNodeProduct{tag:"ItfTupleTerminationMeasure",fields:[]any{x.Tuple,x.Cond},kind:3},true}
    case *NonItfTupleTerminationMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return sourceTerminationMeasureProduct(x,"NonItfTupleTerminationMeasure")}
        if x!=nil{return scopedCGNodeProduct{tag:"NonItfTupleTerminationMeasure",fields:[]any{x.Tuple,x.Cond},kind:3},true}
    case *AccessiblePredicate:
        if x!=nil{return scopedCGNodeProduct{tag:"Predicate",fields:[]any{x.Op},kind:3},true}
    case *AccessibleExprAccess:
        if x!=nil{return scopedCGNodeProduct{tag:"ExprAccess",fields:[]any{x.Op},kind:3},true}
    case *AccessibleAddress:
        if x!=nil{return scopedCGNodeProduct{tag:"Address",fields:[]any{x.Op},kind:3},true}
    case *AccessiblePredExpr:
        if x!=nil{return scopedCGNodeProduct{tag:"PredExpr",fields:[]any{x.Op},kind:3},true}
    case *FPredicateAccess:
        if x!=nil{args,known:=sourceLiteralExprProduct(x.sourcePredicateArgs,x,x.Args);if !known{return scopedCGNodeProduct{},false};return scopedCGNodeProduct{tag:"FPredicateAccess",fields:[]any{x.Pred,args},kind:3},true}
    case *MPredicateAccess:
        if x!=nil{args,known:=sourceLiteralExprProduct(x.sourcePredicateArgs,x,x.Args);if !known{return scopedCGNodeProduct{},false};return scopedCGNodeProduct{tag:"MPredicateAccess",fields:[]any{x.Recv,x.Pred,args},kind:3},true}
    case *MemoryPredicateAccess:
        if x!=nil{return scopedCGNodeProduct{tag:"MemoryPredicateAccess",fields:[]any{x.Arg},kind:3},true}
    case *PredExprFold:
        if x!=nil{return scopedCGNodeProduct{tag:"PredExprFold",fields:[]any{x.Base,x.Args,x.P},kind:3},true}
    case *PredExprUnfold:
        if x!=nil{return scopedCGNodeProduct{tag:"PredExprUnfold",fields:[]any{x.Base,x.Args,x.P},kind:3},true}
    case *PredExprInstance:
        if x!=nil{return scopedCGNodeProduct{tag:"PredExprInstance",fields:[]any{x.Base,x.Args},kind:3},true}
    case *Trigger:
        if x!=nil{
            var terms any=x.Exprs
            if x.ScopedSourceTriggerExprsMarked(){v,known:=x.ScopedSourceTriggerExprs();if !known{return scopedCGNodeProduct{},false};terms=v}
            return scopedCGNodeProduct{tag:"Trigger",fields:[]any{terms},kind:3},true
        }
    case *SepForall:
        if x!=nil{
            var vars,triggers any=x.Vars,x.Triggers
            if x.ScopedSourceQuantifierMarked(){f,known:=x.ScopedSourceQuantifierFields();if !known{return scopedCGNodeProduct{},false};vars,triggers=f.Vars,f.Triggers}
            return scopedCGNodeProduct{tag:"SepForall",fields:[]any{vars,triggers,x.Body},kind:3},true
        }
    case *Label:
        if x!=nil{return scopedCGNodeProduct{tag:"Label",fields:[]any{x.Id},kind:3},true}
    case *Continue:
        if x!=nil{return scopedCGNodeProduct{tag:"Continue",fields:[]any{x.Label,x.EscLabel},kind:3},true}
    case *Break:
        if x!=nil{return scopedCGNodeProduct{tag:"Break",fields:[]any{x.Label,x.EscLabel},kind:3},true}
    case *While:
        if x!=nil{return scopedCGNodeProduct{tag:"While",fields:[]any{x.Cond,x.Invs,x.TerminationMeasure,x.Body},kind:3},true}
    case *Initialization:
        if x!=nil{return scopedCGNodeProduct{tag:"Initialization",fields:[]any{x.Left},kind:3},true}
    case *SingleAss:
        if x!=nil{return scopedCGNodeProduct{tag:"SingleAss",fields:[]any{x.Left,x.Right},kind:3},true}
    case *MakeSlice:
        if x!=nil{return scopedCGNodeProduct{tag:"MakeSlice",fields:[]any{x.Target,x.TypeParam,x.LenArg,x.CapArg},kind:3},true}
    case *MakeChannel:
        if x!=nil{return scopedCGNodeProduct{tag:"MakeChannel",fields:[]any{x.Target,x.TypeParam,x.BufferSizeArg,x.IsChannel,x.BufferSize},kind:3},true}
    case *MakeMap:
        if x!=nil{return scopedCGNodeProduct{tag:"MakeMap",fields:[]any{x.Target,x.TypeParam,x.InitialSpaceArg},kind:3},true}
    case *New:
        if x!=nil{return scopedCGNodeProduct{tag:"New",fields:[]any{x.Target,x.Expr},kind:3},true}
    case *SafeTypeAssertion:
        if x!=nil{return scopedCGNodeProduct{tag:"SafeTypeAssertion",fields:[]any{x.ResTarget,x.SuccessTarget,x.Expr,x.Typ},kind:3},true}
    case *FunctionCall:
        if x!=nil{return scopedCGNodeProduct{tag:"FunctionCall",fields:[]any{x.Targets,x.Func,x.Args},kind:3},true}
    case *GoFunctionCall:
        if x!=nil{return scopedCGNodeProduct{tag:"GoFunctionCall",fields:[]any{x.Func,x.Args},kind:3},true}
    case *GoMethodCall:
        if x!=nil{return scopedCGNodeProduct{tag:"GoMethodCall",fields:[]any{x.Recv,x.Meth,x.Args},kind:3},true}
    case *Defer:
        if x!=nil{return scopedCGNodeProduct{tag:"Defer",fields:[]any{x.Stmt},kind:3},true}
    case *Assert:
        if x!=nil{return scopedCGNodeProduct{tag:"Assert",fields:[]any{x.Ass},kind:3},true}
    case *Refute:
        if x!=nil{return scopedCGNodeProduct{tag:"Refute",fields:[]any{x.Ass},kind:3},true}
    case *Inhale:
        if x!=nil{return scopedCGNodeProduct{tag:"Inhale",fields:[]any{x.Ass},kind:3},true}
    case *Exhale:
        if x!=nil{return scopedCGNodeProduct{tag:"Exhale",fields:[]any{x.Ass},kind:3},true}
    case *AssertByProof:
        if x!=nil{return scopedCGNodeProduct{tag:"AssertByProof",fields:[]any{x.Ass,x.Proof},kind:3},true}
    case *AssertByContra:
        if x!=nil{return scopedCGNodeProduct{tag:"AssertByContra",fields:[]any{x.Ass,x.Proof},kind:3},true}
    case *AssignSuchThat:
        if x!=nil{return scopedCGNodeProduct{tag:"AssignSuchThat",fields:[]any{x.V,x.Cond},kind:3},true}
    case *PackageWand:
        if x!=nil{return scopedCGNodeProduct{tag:"PackageWand",fields:[]any{x.Wand,x.Block},kind:3},true}
    case *ApplyWand:
        if x!=nil{return scopedCGNodeProduct{tag:"ApplyWand",fields:[]any{x.Wand},kind:3},true}
    case *Outline:
        if x!=nil{
            if x.ScopedSourceOutlineFieldsMarked(){
                f,known:=x.ScopedSourceOutlineFields();if !known{return scopedCGNodeProduct{},false}
                return scopedCGNodeProduct{tag:"Outline",fields:[]any{x.Name,f.Pres,f.Posts,f.Termination,f.Annotations,x.Body,x.Trusted},kind:3},true
            }
            return scopedCGNodeProduct{tag:"Outline",fields:[]any{x.Name,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,x.Trusted},kind:3},true
        }
    case *Critical:
        if x!=nil{return scopedCGNodeProduct{tag:"Critical",fields:[]any{x.Inv,x.InvIsInv,x.OpenInvs,x.Body},kind:3},true}
    case *Send:
        if x!=nil{return scopedCGNodeProduct{tag:"Send",fields:[]any{x.Channel,x.Expr,x.SendChannel,x.SendGivenPerm,x.SendGotPerm},kind:3},true}
    case *SafeReceive:
        if x!=nil{return scopedCGNodeProduct{tag:"SafeReceive",fields:[]any{x.ResTarget,x.SuccessTarget,x.Channel,x.RecvChannel,x.RecvGivenPerm,x.RecvGotPerm,x.Closed},kind:3},true}
    case *SafeMapLookup:
        if x!=nil{return scopedCGNodeProduct{tag:"SafeMapLookup",fields:[]any{x.ResTarget,x.SuccessTarget,x.MapLookup},kind:3},true}
    case *EffectfulConversion:
        if x!=nil{return scopedCGNodeProduct{tag:"EffectfulConversion",fields:[]any{x.Target,x.NewType,x.Expr},kind:3},true}
    case *NewMapLit:
        if x!=nil{
            v,known:=sourceLiteralMapProduct(x.sourceLiteralMapEntries,x,x.Entries);if !known{return scopedCGNodeProduct{},false}
            return scopedCGNodeProduct{tag:"NewMapLit",fields:[]any{x.Target,x.Keys,x.Values,v},kind:3},true
        }
    case *AssigneeVar:
        if x!=nil{return scopedCGNodeProduct{tag:"Var",fields:[]any{x.Op},kind:4},true}
    case *AssigneePointer:
        if x!=nil{return scopedCGNodeProduct{tag:"Pointer",fields:[]any{x.Op},kind:4},true}
    case *AssigneeField:
        if x!=nil{return scopedCGNodeProduct{tag:"Field",fields:[]any{x.Op},kind:4},true}
    case *AssigneeIndex:
        if x!=nil{return scopedCGNodeProduct{tag:"Index",fields:[]any{x.Op},kind:4},true}
    case *PatternMatchCaseExp:
        if x!=nil{return scopedCGNodeProduct{tag:"PatternMatchCaseExp",fields:[]any{x.MExp,x.Exp},kind:3},true}
    case *PatternMatchAss:
        if x!=nil{return scopedCGNodeProduct{tag:"PatternMatchAss",fields:[]any{x.Exp,x.Cases,x.Default},kind:3},true}
    case *PatternMatchCaseAss:
        if x!=nil{return scopedCGNodeProduct{tag:"PatternMatchCaseAss",fields:[]any{x.MExp,x.Ass},kind:3},true}
    case *PatternMatchStmt:
        if x!=nil{return scopedCGNodeProduct{tag:"PatternMatchStmt",fields:[]any{x.Exp,x.Cases,x.Strict},kind:3},true}
    case *PatternMatchCaseStmt:
        if x!=nil{return scopedCGNodeProduct{tag:"PatternMatchCaseStmt",fields:[]any{x.MExp,x.Body},kind:3},true}
    case *MatchValue:
        if x!=nil{return scopedCGNodeProduct{tag:"MatchValue",fields:[]any{x.Exp},kind:3},true}
    case *MatchBindVar:
        if x!=nil{return scopedCGNodeProduct{tag:"MatchBindVar",fields:[]any{x.Name,x.Typ},kind:3},true}
    case *MatchAdt:
        if x!=nil{return scopedCGNodeProduct{tag:"MatchAdt",fields:[]any{x.Clause,x.Expr},kind:3},true}
    case *MatchWildcard:
        if x!=nil{return scopedCGNodeProduct{tag:"MatchWildcard",fields:[]any{},kind:3},true}
    case *Fold:
        if x!=nil{return scopedCGNodeProduct{tag:"Fold",fields:[]any{x.Acc},kind:3},true}
    case *Unfold:
        if x!=nil{return scopedCGNodeProduct{tag:"Unfold",fields:[]any{x.Acc},kind:3},true}
    case *AddressableVar:
        if x!=nil{return scopedCGNodeProduct{tag:"Var",fields:[]any{x.Op},kind:5},true}
    case *AddressableGlobalVar:
        if x!=nil{return scopedCGNodeProduct{tag:"GlobalVar",fields:[]any{x.Op},kind:5},true}
    case *AddressablePointer:
        if x!=nil{return scopedCGNodeProduct{tag:"Pointer",fields:[]any{x.Op},kind:5},true}
    case *AddressableField:
        if x!=nil{return scopedCGNodeProduct{tag:"Field",fields:[]any{x.Op},kind:5},true}
    case *AddressableIndex:
        if x!=nil{return scopedCGNodeProduct{tag:"Index",fields:[]any{x.Op},kind:5},true}
    }
    return scopedCGNodeProduct{},false
}

func ScopedCGNodeEqual(a,b Node)(bool,bool){
    l,lk:=scopedCGNodeShape(a);r,rk:=scopedCGNodeShape(b)
    if !lk||!rk{return false,false}
    if a==b{return true,true}
    if l.kind!=r.kind||l.tag!=r.tag{return false,true}
    switch x:=a.(type){
    case *Outline:if x.ScopedSourceOutlineFieldsMarked()!=b.(*Outline).ScopedSourceOutlineFieldsMarked(){return false,false}
    case *FPredicateAccess:if x.ScopedSourcePredicateArgsMarked()!=b.(*FPredicateAccess).ScopedSourcePredicateArgsMarked(){return false,false}
    case *MPredicateAccess:if x.ScopedSourcePredicateArgsMarked()!=b.(*MPredicateAccess).ScopedSourcePredicateArgsMarked(){return false,false}
    }
    switch l.kind{
    case 1:return ScopedCGExprEqual(a.(Expr),b.(Expr))
    case 2:return ScopedSourceInternalProxyEqual(a.(Proxy),b.(Proxy))
    case 6:return ScopedCGMemberEqual(a.(Member),b.(Member))
    case 7:return scopedCGMemberChildEqual(a,b)
    case 8:return scopedSourceTypeComponentEqual(a.(*Field),b.(*Field))
    }
    end:=len(l.fields)
    if l.kind==3&&(l.tag=="Outline"||l.tag=="PatternMatchStmt"){
        // Source generated equals compares primitive trusted/strict first.
        // Hash below still follows original declaration-order fields.
        end--
        if l.fields[end].(bool)!=r.fields[end].(bool){return false,true}
    }
    for i,f:=range l.fields[:end]{
        same,known:=scopedCGNodeFieldEqual(f,r.fields[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func ScopedCGNodeSame(a,b Node)(bool,bool){
    if _,ok:=scopedCGNodeShape(a);!ok{return false,false}
    if _,ok:=scopedCGNodeShape(b);!ok{return false,false}
    return a==b,true
}

// Source Some/None structural law over the existing value projection.
// This does not infer the Some object's identity from its elements.
func scopedCGExprOptionEqual(a,b ExprOpt)(bool,bool){
    if a.Defined!=b.Defined{return false,true}
    if !a.Defined{return true,true}
    return ScopedCGExprEqual(a.Value,b.Value)
}

func scopedCGExprOptionHash(a ExprOpt)(uint32,bool){
    if !a.Defined{return util.ScalaCaseClassValueHash("None")}
    h,ok:=ScopedCGExprHash(a.Value)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}

// Structural Vector comparison only for the exact typed fields listed in
// the switch below; the native slice is not a source reference witness.
func scopedCGNodeVectorEqual[T Node](a,b []T)(bool,bool){
    if len(a)!=len(b){return false,true}
    for i,v:=range a{
        same,known:=ScopedCGNodeEqual(v,b[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func scopedCGNodeVectorHash[T Node](v []T)(uint32,bool){
    hashes:=make([]uint32,0,len(v))
    for _,n:=range v{
        h,ok:=ScopedCGNodeHash(n)
        if !ok{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}

func scopedCGStringOptionEqual(a,b *string)(bool,bool){
    if a==nil||b==nil{return a==b,true}
    return scopedSourceTypeComponentEqual(*a,*b)
}
func scopedCGStringOptionHash(v *string)(uint32,bool){
    if v==nil{return util.ScalaCaseClassValueHash("None")}
    h,ok:=util.ScalaUTF16StringHash(*v);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}
func scopedCGStmtOptionEqual(a,b StmtOpt)(bool,bool){
    if a.Defined!=b.Defined{return false,true}
    if !a.Defined{return true,true}
    return ScopedCGNodeEqual(a.Value,b.Value)
}
func scopedCGStmtOptionHash(v StmtOpt)(uint32,bool){
    if !v.Defined{return util.ScalaCaseClassValueHash("None")}
    h,ok:=ScopedCGNodeHash(v.Value);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}
func scopedCGTerminationOptionEqual(a,b TerminationMeasureOpt)(bool,bool){
    if a.Defined!=b.Defined{return false,true}
    if !a.Defined{return true,true}
    return ScopedCGNodeEqual(a.Value,b.Value)
}
func scopedCGTerminationOptionHash(v TerminationMeasureOpt)(uint32,bool){
    if !v.Defined{return util.ScalaCaseClassValueHash("None")}
    h,ok:=ScopedCGNodeHash(v.Value);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",h)
}

func scopedCGNodeFieldEqual(a,b any)(bool,bool){
    switch x:=a.(type){
    case SourceDesugarResultVector[Assertion],SourceDesugarResultVector[TerminationMeasure],SourceDesugarResultVector[*util.BackendAnnotation]:return scopedCGMethodFieldEqual(a,b)
    case Node:
        y,ok:=b.(Node);if !ok{return false,true}
        return ScopedCGNodeEqual(x,y)
    case SourceDesugarResultVector[TopType]:
        y,ok:=b.(SourceDesugarResultVector[TopType]);if !ok{return false,false}
        return sourceProgramTopTypesEqual(x,y)
    case []TopType:
        if _,marked:=b.(SourceDesugarResultVector[TopType]);marked{return false,false}
        y,ok:=b.([]TopType);if !ok||len(x)!=len(y){return false,true}
        for i,t:=range x{
            l,lk:=t.(Type);r,rk:=y[i].(Type)
            if !lk||!rk{return false,false}
            same,known:=ScopedSourceInternalTypeEqual(l,r)
            if !known||!same{return same,known}
        }
        return true,true
    case SourceDesugarResultVector[Member]:
        y,ok:=b.(SourceDesugarResultVector[Member]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []Member:
        if _,marked:=b.(SourceDesugarResultVector[Member]);marked{return false,false}
        y,ok:=b.([]Member);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case *LookupTable:
        y,ok:=b.(*LookupTable);if !ok{return false,true}
        if x==nil||y==nil{return false,false}
        // Source ordinary class: retained table reference, never
        // structural equality of its private mutable/lazy/cache state.
        return x==y,true
    case SourceIndexedExprMap:
        y,ok:=b.(SourceIndexedExprMap);if !ok{return false,true}
        return ScopedSourceIndexedExprMapEqual(x,y)
    case SourceClosureParamMap:
        y,ok:=b.(SourceClosureParamMap);if !ok{return false,true}
        return ScopedSourceClosureParamMapEqual(x,y)
    case ExprOpt:
        if _,marked:=b.(frontend.SourceAstOption[Expr]);marked{return false,false}
        y,ok:=b.(ExprOpt);if !ok{return false,true}
        return scopedCGExprOptionEqual(x,y)
    case SourceDesugarResultVector[BlockDeclaration]:
        y,ok:=b.(SourceDesugarResultVector[BlockDeclaration]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []BlockDeclaration:
        if _,marked:=b.(SourceDesugarResultVector[BlockDeclaration]);marked{return false,false}
        y,ok:=b.([]BlockDeclaration);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[Stmt]:
        y,ok:=b.(SourceDesugarResultVector[Stmt]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []Stmt:
        if _,marked:=b.(SourceDesugarResultVector[Stmt]);marked{return false,false}
        y,ok:=b.([]Stmt);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[*LocalVar]:
        y,ok:=b.(SourceDesugarResultVector[*LocalVar]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []*LocalVar:
        if _,marked:=b.(SourceDesugarResultVector[*LocalVar]);marked{return false,false}
        y,ok:=b.([]*LocalVar);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[Expr]:
        y,ok:=b.(SourceDesugarResultVector[Expr]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []Expr:
        if _,marked:=b.(SourceDesugarResultVector[Expr]);marked{return false,false}
        y,ok:=b.([]Expr);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case SourceDesugarResultVector[Node]:
        y,ok:=b.(SourceDesugarResultVector[Node]);if !ok{return false,false};return sourceWriterNodeVectorEqual(x,y)
    case frontend.SourceAstOption[Expr]:
        y,ok:=b.(frontend.SourceAstOption[Expr]);if !ok{return false,false};return sourcePureMemberBodyEqual(x,y)
    case []Node:
        if _,marked:=b.(SourceDesugarResultVector[Node]);marked{return false,false}
        y,ok:=b.([]Node);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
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
    case SourceDesugarResultVector[TriggerExpr]:
        y,ok:=b.(SourceDesugarResultVector[TriggerExpr]);if !ok{return false,false}
        return sourceWriterNodeVectorEqual(x,y)
    case []TriggerExpr:
        if _,marked:=b.(SourceDesugarResultVector[TriggerExpr]);marked{return false,false}
        y,ok:=b.([]TriggerExpr);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case *string:
        y,ok:=b.(*string);if !ok{return false,true}
        return scopedCGStringOptionEqual(x,y)
    case StmtOpt:
        y,ok:=b.(StmtOpt);if !ok{return false,true}
        return scopedCGStmtOptionEqual(x,y)
    case TerminationMeasureOpt:
        y,ok:=b.(TerminationMeasureOpt);if !ok{return false,true}
        return scopedCGTerminationOptionEqual(x,y)
    case []Assertion, []TerminationMeasure, []*util.BackendAnnotation:
        return scopedCGMethodFieldEqual(a,b)
    case SourceDesugarResultVector[*SourceLiteralMapEntry],[]struct{ F0 Expr; F1 Expr }:
        // NewMapLit.entries is an ordered Seq, just like MathMapLit.
        return scopedCGExprFieldEqual(a,b)
    case string,Type,bool:
        return scopedSourceTypeComponentEqual(a,b)
    case []*PatternMatchCaseExp:
        y,ok:=b.([]*PatternMatchCaseExp);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case []*PatternMatchCaseAss:
        y,ok:=b.([]*PatternMatchCaseAss);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case []*PatternMatchCaseStmt:
        y,ok:=b.([]*PatternMatchCaseStmt);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case []MatchPattern:
        y,ok:=b.([]MatchPattern);if !ok{return false,true}
        return scopedCGNodeVectorEqual(x,y)
    case AssertionOpt:
        y,ok:=b.(AssertionOpt);if !ok{return false,true}
        return scopedCGAssertionOptionEqual(x,y)
    default:return false,false
    }
}

func ScopedCGNodeHash(n Node)(uint32,bool){
    p,ok:=scopedCGNodeShape(n)
    if !ok{return 0,false}
    switch p.kind{
    case 1:return ScopedCGExprHash(n.(Expr))
    case 2:return ScopedSourceInternalProxyHash(n.(Proxy))
    case 6:return ScopedCGMemberHash(n.(Member))
    case 7:return scopedCGMemberChildHash(n)
    case 8:return scopedSourceTypeComponentHash(n.(*Field))
    }
    hashes:=make([]uint32,0,len(p.fields))
    for _,field:=range p.fields{
        h,known:=scopedCGNodeFieldHash(field)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash(p.tag,hashes...)
}

func scopedCGNodeFieldHash(v any)(uint32,bool){
    switch x:=v.(type){
    case SourceDesugarResultVector[Assertion],SourceDesugarResultVector[TerminationMeasure],SourceDesugarResultVector[*util.BackendAnnotation]:return scopedCGMethodFieldHash(v)
    case Node:return ScopedCGNodeHash(x)
    case SourceDesugarResultVector[TopType]:return sourceProgramTopTypesHash(x)
    case SourceDesugarResultVector[Member]:return sourceWriterNodeVectorHash(x)
    case []TopType:
        hashes:=make([]uint32,0,len(x))
        for _,t:=range x{
            typ,ok:=t.(Type);if !ok{return 0,false}
            h,known:=ScopedSourceInternalTypeHash(typ);if !known{return 0,false}
            hashes=append(hashes,h)
        }
        return util.ScalaVectorValueHash(hashes),true
    case []Member:return scopedCGNodeVectorHash(x)
    case *LookupTable:
        if x==nil{return 0,false}
        // Actual ordinary source object identity, same process seed as
        // other reviewed native source ordinary objects; not JVM number.
        return uint32(maphash.Comparable(util.ScalaSourceObjectIdentitySeed(),x)),true
    case SourceIndexedExprMap:return ScopedSourceIndexedExprMapHash(x)
    case SourceClosureParamMap:return ScopedSourceClosureParamMapHash(x)
    case ExprOpt:return scopedCGExprOptionHash(x)
    case SourceDesugarResultVector[BlockDeclaration]:return sourceWriterNodeVectorHash(x)
    case []BlockDeclaration:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[Stmt]:return sourceWriterNodeVectorHash(x)
    case []Stmt:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*LocalVar]:return sourceWriterNodeVectorHash(x)
    case []*LocalVar:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[Expr]:return sourceWriterNodeVectorHash(x)
    case []Expr:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[Node]:return sourceWriterNodeVectorHash(x)
    case frontend.SourceAstOption[Expr]:return sourcePureMemberBodyHash(x)
    case []Node:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*BoundVar]:return sourceWriterNodeVectorHash(x)
    case []*BoundVar:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[*Trigger]:return sourceWriterNodeVectorHash(x)
    case []*Trigger:return scopedCGNodeVectorHash(x)
    case SourceDesugarResultVector[TriggerExpr]:return sourceWriterNodeVectorHash(x)
    case []TriggerExpr:return scopedCGNodeVectorHash(x)
    case *string:return scopedCGStringOptionHash(x)
    case StmtOpt:return scopedCGStmtOptionHash(x)
    case TerminationMeasureOpt:return scopedCGTerminationOptionHash(x)
    case []Assertion,[]TerminationMeasure,[]*util.BackendAnnotation:return scopedCGMethodFieldHash(v)
    case SourceDesugarResultVector[*SourceLiteralMapEntry],[]struct{ F0 Expr; F1 Expr }:return scopedCGExprFieldHash(v)
    case string,Type,bool:return scopedSourceTypeComponentHash(v)
    case []*PatternMatchCaseExp:return scopedCGNodeVectorHash(x)
    case []*PatternMatchCaseAss:return scopedCGNodeVectorHash(x)
    case []*PatternMatchCaseStmt:return scopedCGNodeVectorHash(x)
    case []MatchPattern:return scopedCGNodeVectorHash(x)
    case AssertionOpt:return scopedCGAssertionOptionHash(x)
    default:return 0,false
    }
}
