// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Node.scala:25–31, Rewritable.scala:19–47.
// All 253 concrete source Node constructor owners (not Type products).
package internal

import (
    "gobra-direct/reporting"
)

// Per-constructor publication on first successful demand. Shared
// source printer owner is explicit; native mutable carrier occurrences
// remain separate prerequisites.
type sourceSelectedNodeLazy struct{
    monitor sourceInternalLazyMonitor
    // Exact constructor occurrence, installed before publication
    // for this admitted family, never inferred from first demand.
    assignSuchThatOwner Node
    assignSuchThatChildren sourceInternalLazyCell[sourceAssignSuchThatChildrenOwner]
    meta sourceInternalLazyCell[reporting.VprMeta]
    formatted sourceInternalLazyCell[string]
    short sourceInternalLazyCell[string]
}
func selectedSourceNodeLazy(n Node)(*sourceSelectedNodeLazy,bool){
    switch x:=n.(type){
    case *Program:if x!=nil{return x.sourceLazy,true}
    case *Field:if x!=nil{return x.sourceLazy,true}
    case *MethodBodySeqn:if x!=nil{return x.sourceLazy,true}
    case *Block:if x!=nil{return x.sourceLazy,true}
    case *Seqn:if x!=nil{return x.sourceLazy,true}
    case *Label:if x!=nil{return x.sourceLazy,true}
    case *Continue:if x!=nil{return x.sourceLazy,true}
    case *Break:if x!=nil{return x.sourceLazy,true}
    case *If:if x!=nil{return x.sourceLazy,true}
    case *While:if x!=nil{return x.sourceLazy,true}
    case *Initialization:if x!=nil{return x.sourceLazy,true}
    case *SingleAss:if x!=nil{return x.sourceLazy,true}
    case *Return:if x!=nil{return x.sourceLazy,true}
    case *MakeSlice:if x!=nil{return x.sourceLazy,true}
    case *MakeChannel:if x!=nil{return x.sourceLazy,true}
    case *MakeMap:if x!=nil{return x.sourceLazy,true}
    case *New:if x!=nil{return x.sourceLazy,true}
    case *SafeTypeAssertion:if x!=nil{return x.sourceLazy,true}
    case *FunctionCall:if x!=nil{return x.sourceLazy,true}
    case *MethodCall:if x!=nil{return x.sourceLazy,true}
    case *ClosureCall:if x!=nil{return x.sourceLazy,true}
    case *GoFunctionCall:if x!=nil{return x.sourceLazy,true}
    case *GoMethodCall:if x!=nil{return x.sourceLazy,true}
    case *GoClosureCall:if x!=nil{return x.sourceLazy,true}
    case *Defer:if x!=nil{return x.sourceLazy,true}
    case *Assert:if x!=nil{return x.sourceLazy,true}
    case *Refute:if x!=nil{return x.sourceLazy,true}
    case *Assume:if x!=nil{return x.sourceLazy,true}
    case *Inhale:if x!=nil{return x.sourceLazy,true}
    case *Exhale:if x!=nil{return x.sourceLazy,true}
    case *AssertByProof:if x!=nil{return x.sourceLazy,true}
    case *AssertByContra:if x!=nil{return x.sourceLazy,true}
    case *AssignSuchThat:if x!=nil{return x.sourceLazy,true}
    case *Fold:if x!=nil{return x.sourceLazy,true}
    case *Unfold:if x!=nil{return x.sourceLazy,true}
    case *PackageWand:if x!=nil{return x.sourceLazy,true}
    case *ApplyWand:if x!=nil{return x.sourceLazy,true}
    case *Outline:if x!=nil{return x.sourceLazy,true}
    case *Critical:if x!=nil{return x.sourceLazy,true}
    case *Send:if x!=nil{return x.sourceLazy,true}
    case *SafeReceive:if x!=nil{return x.sourceLazy,true}
    case *SafeMapLookup:if x!=nil{return x.sourceLazy,true}
    case *PatternMatchStmt:if x!=nil{return x.sourceLazy,true}
    case *PredExprFold:if x!=nil{return x.sourceLazy,true}
    case *PredExprUnfold:if x!=nil{return x.sourceLazy,true}
    case *EffectfulConversion:if x!=nil{return x.sourceLazy,true}
    case *NewSliceLit:if x!=nil{return x.sourceLazy,true}
    case *NewMapLit:if x!=nil{return x.sourceLazy,true}
    case *GlobalVarDecl:if x!=nil{return x.sourceLazy,true}
    case *GlobalConstDecl:if x!=nil{return x.sourceLazy,true}
    case *Method:if x!=nil{return x.sourceLazy,true}
    case *PureMethod:if x!=nil{return x.sourceLazy,true}
    case *BuiltInMethod:if x!=nil{return x.sourceLazy,true}
    case *MethodSubtypeProof:if x!=nil{return x.sourceLazy,true}
    case *PureMethodSubtypeProof:if x!=nil{return x.sourceLazy,true}
    case *Function:if x!=nil{return x.sourceLazy,true}
    case *PureFunction:if x!=nil{return x.sourceLazy,true}
    case *BuiltInFunction:if x!=nil{return x.sourceLazy,true}
    case *FPredicate:if x!=nil{return x.sourceLazy,true}
    case *BuiltInFPredicate:if x!=nil{return x.sourceLazy,true}
    case *MPredicate:if x!=nil{return x.sourceLazy,true}
    case *BuiltInMPredicate:if x!=nil{return x.sourceLazy,true}
    case *DomainDefinition:if x!=nil{return x.sourceLazy,true}
    case *AdtDefinition:if x!=nil{return x.sourceLazy,true}
    case *DomainAxiom:if x!=nil{return x.sourceLazy,true}
    case *DomainFunc:if x!=nil{return x.sourceLazy,true}
    case *AdtClause:if x!=nil{return x.sourceLazy,true}
    case *MethodBody:if x!=nil{return x.sourceLazy,true}
    case *SpecImplementationProof:if x!=nil{return x.sourceLazy,true}
    case *PatternMatchCaseExp:if x!=nil{return x.sourceLazy,true}
    case *PatternMatchAss:if x!=nil{return x.sourceLazy,true}
    case *PatternMatchCaseAss:if x!=nil{return x.sourceLazy,true}
    case *PatternMatchCaseStmt:if x!=nil{return x.sourceLazy,true}
    case *MatchValue:if x!=nil{return x.sourceLazy,true}
    case *MatchBindVar:if x!=nil{return x.sourceLazy,true}
    case *MatchAdt:if x!=nil{return x.sourceLazy,true}
    case *MatchWildcard:if x!=nil{return x.sourceLazy,true}
    case *SepAnd:if x!=nil{return x.sourceLazy,true}
    case *ExprAssertion:if x!=nil{return x.sourceLazy,true}
    case *Implication:if x!=nil{return x.sourceLazy,true}
    case *Access:if x!=nil{return x.sourceLazy,true}
    case *ItfMethodWildcardMeasure:if x!=nil{return x.sourceLazy,true}
    case *NonItfMethodWildcardMeasure:if x!=nil{return x.sourceLazy,true}
    case *ItfTupleTerminationMeasure:if x!=nil{return x.sourceLazy,true}
    case *NonItfTupleTerminationMeasure:if x!=nil{return x.sourceLazy,true}
    case *FPredicateAccess:if x!=nil{return x.sourceLazy,true}
    case *MPredicateAccess:if x!=nil{return x.sourceLazy,true}
    case *MemoryPredicateAccess:if x!=nil{return x.sourceLazy,true}
    case *Let:if x!=nil{return x.sourceLazy,true}
    case *Trigger:if x!=nil{return x.sourceLazy,true}
    case *SepForall:if x!=nil{return x.sourceLazy,true}
    case *MagicWand:if x!=nil{return x.sourceLazy,true}
    case *PredExprInstance:if x!=nil{return x.sourceLazy,true}
    case *ClosureSpec:if x!=nil{return x.sourceLazy,true}
    case *FullPerm:if x!=nil{return x.sourceLazy,true}
    case *NoPerm:if x!=nil{return x.sourceLazy,true}
    case *WildcardPerm:if x!=nil{return x.sourceLazy,true}
    case *BoundVar:if x!=nil{return x.sourceLazy,true}
    case *LocalVar:if x!=nil{return x.sourceLazy,true}
    case *GlobalVar:if x!=nil{return x.sourceLazy,true}
    case *FunctionProxy:if x!=nil{return x.sourceLazy,true}
    case *MethodProxy:if x!=nil{return x.sourceLazy,true}
    case *DomainFuncProxy:if x!=nil{return x.sourceLazy,true}
    case *AdtClauseProxy:if x!=nil{return x.sourceLazy,true}
    case *FunctionLitProxy:if x!=nil{return x.sourceLazy,true}
    case *FPredicateProxy:if x!=nil{return x.sourceLazy,true}
    case *MPredicateProxy:if x!=nil{return x.sourceLazy,true}
    case *LabelProxy:if x!=nil{return x.sourceLazy,true}
    case *GlobalVarProxy:if x!=nil{return x.sourceLazy,true}
    case *PatternMatchExp:if x!=nil{return x.sourceLazy,true}
    case *Unfolding:if x!=nil{return x.sourceLazy,true}
    case *Asserting:if x!=nil{return x.sourceLazy,true}
    case *PureLet:if x!=nil{return x.sourceLazy,true}
    case *Old:if x!=nil{return x.sourceLazy,true}
    case *LabeledOld:if x!=nil{return x.sourceLazy,true}
    case *Conditional:if x!=nil{return x.sourceLazy,true}
    case *PureForall:if x!=nil{return x.sourceLazy,true}
    case *Exists:if x!=nil{return x.sourceLazy,true}
    case *FractionalPerm:if x!=nil{return x.sourceLazy,true}
    case *CurrentPerm:if x!=nil{return x.sourceLazy,true}
    case *PermMinus:if x!=nil{return x.sourceLazy,true}
    case *PermAdd:if x!=nil{return x.sourceLazy,true}
    case *PermSub:if x!=nil{return x.sourceLazy,true}
    case *PermMul:if x!=nil{return x.sourceLazy,true}
    case *PermDiv:if x!=nil{return x.sourceLazy,true}
    case *PermLtCmp:if x!=nil{return x.sourceLazy,true}
    case *PermLeCmp:if x!=nil{return x.sourceLazy,true}
    case *PermGtCmp:if x!=nil{return x.sourceLazy,true}
    case *PermGeCmp:if x!=nil{return x.sourceLazy,true}
    case *TypeAssertion:if x!=nil{return x.sourceLazy,true}
    case *TypeOf:if x!=nil{return x.sourceLazy,true}
    case *IsComparableType:if x!=nil{return x.sourceLazy,true}
    case *IsComparableInterface:if x!=nil{return x.sourceLazy,true}
    case *IsBehaviouralSubtype:if x!=nil{return x.sourceLazy,true}
    case *ToInterface:if x!=nil{return x.sourceLazy,true}
    case *PointerTExpr:if x!=nil{return x.sourceLazy,true}
    case *DefinedTExpr:if x!=nil{return x.sourceLazy,true}
    case *BoolTExpr:if x!=nil{return x.sourceLazy,true}
    case *StringTExpr:if x!=nil{return x.sourceLazy,true}
    case *Float32TExpr:if x!=nil{return x.sourceLazy,true}
    case *Float64TExpr:if x!=nil{return x.sourceLazy,true}
    case *IntTExpr:if x!=nil{return x.sourceLazy,true}
    case *StructTExpr:if x!=nil{return x.sourceLazy,true}
    case *ArrayTExpr:if x!=nil{return x.sourceLazy,true}
    case *SliceTExpr:if x!=nil{return x.sourceLazy,true}
    case *MapTExpr:if x!=nil{return x.sourceLazy,true}
    case *PermTExpr:if x!=nil{return x.sourceLazy,true}
    case *SequenceTExpr:if x!=nil{return x.sourceLazy,true}
    case *SetTExpr:if x!=nil{return x.sourceLazy,true}
    case *MultisetTExpr:if x!=nil{return x.sourceLazy,true}
    case *MathMapTExpr:if x!=nil{return x.sourceLazy,true}
    case *OptionTExpr:if x!=nil{return x.sourceLazy,true}
    case *TupleTExpr:if x!=nil{return x.sourceLazy,true}
    case *Low:if x!=nil{return x.sourceLazy,true}
    case *LowContext:if x!=nil{return x.sourceLazy,true}
    case *Rel:if x!=nil{return x.sourceLazy,true}
    case *PredicateConstructor:if x!=nil{return x.sourceLazy,true}
    case *OptionNone:if x!=nil{return x.sourceLazy,true}
    case *OptionSome:if x!=nil{return x.sourceLazy,true}
    case *OptionGet:if x!=nil{return x.sourceLazy,true}
    case *Multiplicity:if x!=nil{return x.sourceLazy,true}
    case *Length:if x!=nil{return x.sourceLazy,true}
    case *Capacity:if x!=nil{return x.sourceLazy,true}
    case *IndexedExp:if x!=nil{return x.sourceLazy,true}
    case *ArrayUpdate:if x!=nil{return x.sourceLazy,true}
    case *SequenceLit:if x!=nil{return x.sourceLazy,true}
    case *RangeSequence:if x!=nil{return x.sourceLazy,true}
    case *SequenceAppend:if x!=nil{return x.sourceLazy,true}
    case *GhostCollectionUpdate:if x!=nil{return x.sourceLazy,true}
    case *SequenceDrop:if x!=nil{return x.sourceLazy,true}
    case *SequenceTake:if x!=nil{return x.sourceLazy,true}
    case *SequenceConversion:if x!=nil{return x.sourceLazy,true}
    case *Union:if x!=nil{return x.sourceLazy,true}
    case *Intersection:if x!=nil{return x.sourceLazy,true}
    case *SetMinus:if x!=nil{return x.sourceLazy,true}
    case *Subset:if x!=nil{return x.sourceLazy,true}
    case *Contains:if x!=nil{return x.sourceLazy,true}
    case *SetLit:if x!=nil{return x.sourceLazy,true}
    case *SetConversion:if x!=nil{return x.sourceLazy,true}
    case *MultisetLit:if x!=nil{return x.sourceLazy,true}
    case *MultisetConversion:if x!=nil{return x.sourceLazy,true}
    case *MathMapLit:if x!=nil{return x.sourceLazy,true}
    case *MapKeys:if x!=nil{return x.sourceLazy,true}
    case *MapValues:if x!=nil{return x.sourceLazy,true}
    case *MapConversion:if x!=nil{return x.sourceLazy,true}
    case *PureFunctionCall:if x!=nil{return x.sourceLazy,true}
    case *PureMethodCall:if x!=nil{return x.sourceLazy,true}
    case *PureClosureCall:if x!=nil{return x.sourceLazy,true}
    case *DomainFunctionCall:if x!=nil{return x.sourceLazy,true}
    case *Deref:if x!=nil{return x.sourceLazy,true}
    case *Ref:if x!=nil{return x.sourceLazy,true}
    case *FieldRef:if x!=nil{return x.sourceLazy,true}
    case *StructUpdate:if x!=nil{return x.sourceLazy,true}
    case *AdtDestructor:if x!=nil{return x.sourceLazy,true}
    case *AdtDiscriminator:if x!=nil{return x.sourceLazy,true}
    case *Negation:if x!=nil{return x.sourceLazy,true}
    case *EqCmp:if x!=nil{return x.sourceLazy,true}
    case *UneqCmp:if x!=nil{return x.sourceLazy,true}
    case *GhostEqCmp:if x!=nil{return x.sourceLazy,true}
    case *GhostUneqCmp:if x!=nil{return x.sourceLazy,true}
    case *LessCmp:if x!=nil{return x.sourceLazy,true}
    case *AtMostCmp:if x!=nil{return x.sourceLazy,true}
    case *GreaterCmp:if x!=nil{return x.sourceLazy,true}
    case *AtLeastCmp:if x!=nil{return x.sourceLazy,true}
    case *And:if x!=nil{return x.sourceLazy,true}
    case *Or:if x!=nil{return x.sourceLazy,true}
    case *Add:if x!=nil{return x.sourceLazy,true}
    case *Sub:if x!=nil{return x.sourceLazy,true}
    case *Mul:if x!=nil{return x.sourceLazy,true}
    case *Mod:if x!=nil{return x.sourceLazy,true}
    case *Div:if x!=nil{return x.sourceLazy,true}
    case *BitAnd:if x!=nil{return x.sourceLazy,true}
    case *BitOr:if x!=nil{return x.sourceLazy,true}
    case *BitXor:if x!=nil{return x.sourceLazy,true}
    case *BitClear:if x!=nil{return x.sourceLazy,true}
    case *ShiftLeft:if x!=nil{return x.sourceLazy,true}
    case *ShiftRight:if x!=nil{return x.sourceLazy,true}
    case *BitNeg:if x!=nil{return x.sourceLazy,true}
    case *Conversion:if x!=nil{return x.sourceLazy,true}
    case *Receive:if x!=nil{return x.sourceLazy,true}
    case *DfltVal:if x!=nil{return x.sourceLazy,true}
    case *IntLit:if x!=nil{return x.sourceLazy,true}
    case *PermLit:if x!=nil{return x.sourceLazy,true}
    case *BoolLit:if x!=nil{return x.sourceLazy,true}
    case *StringLit:if x!=nil{return x.sourceLazy,true}
    case *NilLit:if x!=nil{return x.sourceLazy,true}
    case *FunctionLit:if x!=nil{return x.sourceLazy,true}
    case *PureFunctionLit:if x!=nil{return x.sourceLazy,true}
    case *ClosureImplements:if x!=nil{return x.sourceLazy,true}
    case *ClosureObject:if x!=nil{return x.sourceLazy,true}
    case *FunctionObject:if x!=nil{return x.sourceLazy,true}
    case *MethodObject:if x!=nil{return x.sourceLazy,true}
    case *Slice:if x!=nil{return x.sourceLazy,true}
    case *Tuple:if x!=nil{return x.sourceLazy,true}
    case *ArrayLit:if x!=nil{return x.sourceLazy,true}
    case *StructLit:if x!=nil{return x.sourceLazy,true}
    case *AdtConstructorLit:if x!=nil{return x.sourceLazy,true}
    case *AssigneeVar:if x!=nil{return x.sourceLazy,true}
    case *AssigneePointer:if x!=nil{return x.sourceLazy,true}
    case *AssigneeField:if x!=nil{return x.sourceLazy,true}
    case *AssigneeIndex:if x!=nil{return x.sourceLazy,true}
    case *AccessiblePredicate:if x!=nil{return x.sourceLazy,true}
    case *AccessibleExprAccess:if x!=nil{return x.sourceLazy,true}
    case *AccessibleAddress:if x!=nil{return x.sourceLazy,true}
    case *AccessiblePredExpr:if x!=nil{return x.sourceLazy,true}
    case *AddressableVar:if x!=nil{return x.sourceLazy,true}
    case *AddressableGlobalVar:if x!=nil{return x.sourceLazy,true}
    case *AddressablePointer:if x!=nil{return x.sourceLazy,true}
    case *AddressableField:if x!=nil{return x.sourceLazy,true}
    case *AddressableIndex:if x!=nil{return x.sourceLazy,true}
    case *ParameterIn:if x!=nil{return x.sourceLazy,true}
    case *ParameterOut:if x!=nil{return x.sourceLazy,true}
    case *GlobalConstVal:if x!=nil{return x.sourceLazy,true}
    }
    return nil,false
}
func recreateSourceSelectedLazyNode(n Node,info func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    switch x:=n.(type){
    case *Program:
        if x.ScopedSourceProgramMarked(){
            f,known:=x.ScopedSourceProgramFields();if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceProgram(f,x.Table,info()),true
        }
        return NewProgram(x.Types,x.Members,x.Table,info()),true
    case *Field:return NewField(x.Name,x.Typ,x.Ghost,info()),true
    case *MethodBodySeqn:
        if x.sourceWriterStmts!=nil{
            stmts,known:=sourceWriterNodeVector(x.sourceWriterStmts,x,x.Stmts);if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceWriterMethodBodySeqn(stmts,info()),true
        }
        return NewMethodBodySeqn(x.Stmts,info()),true
    case *Block:
        if x.sourceWriterDecls!=nil||x.sourceWriterStmts!=nil{
            decls,known:=sourceWriterNodeVector(x.sourceWriterDecls,x,x.Decls);if !known{panic(sourceDesugarResultVectorUnavailable{})}
            stmts,known:=sourceWriterNodeVector(x.sourceWriterStmts,x,x.Stmts);if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceWriterBlock(decls,stmts,info()),true
        }
        return NewBlock(x.Decls,x.Stmts,info()),true
    case *Seqn:
        if x.sourceWriterStmts!=nil{
            stmts,known:=sourceWriterNodeVector(x.sourceWriterStmts,x,x.Stmts);if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceWriterSeqn(stmts,info()),true
        }
        return NewSeqn(x.Stmts,info()),true
    case *Label:return NewLabel(x.Id,info()),true
    case *Continue:return NewContinue(x.Label,x.EscLabel,info()),true
    case *Break:return NewBreak(x.Label,x.EscLabel,info()),true
    case *If:return NewIf(x.Cond,x.Thn,x.Els,info()),true
    case *While:return NewWhile(x.Cond,x.Invs,x.TerminationMeasure,x.Body,info()),true
    case *Initialization:return NewInitialization(x.Left,info()),true
    case *SingleAss:return NewSingleAss(x.Left,x.Right,info()),true
    // Fold, Unfold, NewSliceLit and NewMapLit already recreate through
    // the earlier constructor-specific lazy-state hook.
    case *Return:return NewReturn(info()),true
    case *MakeSlice:return NewMakeSlice(x.Target,x.TypeParam,x.LenArg,x.CapArg,info()),true
    case *MakeChannel:return NewMakeChannel(x.Target,x.TypeParam,x.BufferSizeArg,x.IsChannel,x.BufferSize,info()),true
    case *MakeMap:return NewMakeMap(x.Target,x.TypeParam,x.InitialSpaceArg,info()),true
    case *New:return NewNew(x.Target,x.Expr,info()),true
    case *SafeTypeAssertion:return NewSafeTypeAssertion(x.ResTarget,x.SuccessTarget,x.Expr,x.Typ,info()),true
    case *FunctionCall:return NewFunctionCall(x.Targets,x.Func,x.Args,info()),true
    case *MethodCall:
        if x.ScopedSourceCallVectorsMarked(){
            targets,args,known:=x.ScopedSourceCallVectors();if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceMethodCall(targets,x.Recv,x.Meth,args,info()),true
        }
        return NewMethodCall(x.Targets,x.Recv,x.Meth,x.Args,info()),true
    case *ClosureCall:return NewClosureCall(x.Targets,x.Closure,x.Args,x.Spec,info()),true
    case *GoFunctionCall:return NewGoFunctionCall(x.Func,x.Args,info()),true
    case *GoMethodCall:return NewGoMethodCall(x.Recv,x.Meth,x.Args,info()),true
    case *GoClosureCall:return NewGoClosureCall(x.Closure,x.Args,x.Spec,info()),true
    case *Defer:return NewDefer(x.Stmt,info()),true
    case *Assert:return NewAssert(x.Ass,info()),true
    case *Refute:return NewRefute(x.Ass,info()),true
    case *Assume:return NewAssume(x.Ass,info()),true
    case *Inhale:return NewInhale(x.Ass,info()),true
    case *Exhale:return NewExhale(x.Ass,info()),true
    case *AssertByProof:return NewAssertByProof(x.Ass,x.Proof,info()),true
    case *AssertByContra:return NewAssertByContra(x.Ass,x.Proof,info()),true
    case *AssignSuchThat:return NewAssignSuchThat(x.V,x.Cond,info()),true
    case *PackageWand:return NewPackageWand(x.Wand,x.Block,info()),true
    case *ApplyWand:return NewApplyWand(x.Wand,info()),true
    case *Outline:
        if x.ScopedSourceOutlineFieldsMarked(){f,known:=x.ScopedSourceOutlineFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceOutline(x.Name,f,x.Body,x.Trusted,info()),true}
        return NewOutline(x.Name,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,x.Trusted,info()),true
    case *Critical:return NewCritical(x.Inv,x.InvIsInv,x.OpenInvs,x.Body,info()),true
    case *Send:return NewSend(x.Channel,x.Expr,x.SendChannel,x.SendGivenPerm,x.SendGotPerm,info()),true
    case *SafeReceive:return NewSafeReceive(x.ResTarget,x.SuccessTarget,x.Channel,x.RecvChannel,x.RecvGivenPerm,x.RecvGotPerm,x.Closed,info()),true
    case *SafeMapLookup:return NewSafeMapLookup(x.ResTarget,x.SuccessTarget,x.MapLookup,info()),true
    case *PatternMatchStmt:return NewPatternMatchStmt(x.Exp,x.Cases,x.Strict,info()),true
    case *PredExprFold:return NewPredExprFold(x.Base,x.Args,x.P,info()),true
    case *PredExprUnfold:return NewPredExprUnfold(x.Base,x.Args,x.P,info()),true
    case *EffectfulConversion:return NewEffectfulConversion(x.Target,x.NewType,x.Expr,info()),true
    case *GlobalConstDecl:return NewGlobalConstDecl(x.Left,x.Right,info()),true
    case *Method:
        if x.ScopedSourceImpureMarked(){f,known:=x.ScopedSourceImpureFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceImpureMethod(x.Receiver,x.Name,f,info()),true}
        return NewMethod(x.Receiver,x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,info()),true
    case *PureMethod:
        if x.ScopedSourcePureMarked(){f,known:=x.ScopedSourcePureFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourcePureMethod(x.Receiver,x.Name,f,x.IsOpaque,info()),true}
        return nil,false
    case *MethodSubtypeProof:return NewMethodSubtypeProof(x.SubProxy,x.SuperT,x.SuperProxy,x.Receiver,x.Args,x.Results,x.Body,info()),true
    case *Function:
        if x.ScopedSourceImpureMarked(){f,known:=x.ScopedSourceImpureFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceImpureFunction(x.Name,f,info()),true}
        return NewFunction(x.Name,x.Args,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,info()),true
    case *PureFunction:
        if x.ScopedSourcePureMarked(){f,known:=x.ScopedSourcePureFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourcePureFunction(x.Name,f,x.IsOpaque,info()),true}
        return nil,false
    case *FPredicate:
        if x.ScopedSourcePredicateMemberMarked(){f,known:=x.ScopedSourcePredicateMemberFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceFPredicate(x.Name,f,info()),true}
        return NewFPredicate(x.Name,x.Args,x.Body,info()),true
    case *MPredicate:
        if x.ScopedSourcePredicateMemberMarked(){f,known:=x.ScopedSourcePredicateMemberFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceMPredicate(x.Receiver,x.Name,f,info()),true}
        return NewMPredicate(x.Receiver,x.Name,x.Args,x.Body,info()),true
    case *DomainDefinition:
        if x.ScopedSourceDomainMarked(){f,known:=x.ScopedSourceDomainFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceDomainDefinition(x.Name,f,info()),true}
        return NewDomainDefinition(x.Name,x.Funcs,x.Axioms,info()),true
    case *AdtDefinition:
        if x.sourceClauses!=nil{v,known:=x.SourceDefinitionClauses();if !known{panic(sourceStructFieldsVectorUnavailable{})};return NewSourceAdtDefinition(x.Name,v,info()),true}
        return NewAdtDefinition(x.Name,x.Clauses,info()),true
    case *DomainAxiom:return NewDomainAxiom(x.Expr,info()),true
    case *DomainFunc:
        if x.ScopedSourceDomainFuncMarked(){a,known:=x.ScopedSourceDomainArgs();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceDomainFunc(x.Name,a,x.Results,info()),true}
        return NewDomainFunc(x.Name,x.Args,x.Results,info()),true
    case *AdtClause:
        if x.sourceArgs!=nil{v,known:=x.SourceDefinitionArgs();if !known{panic(sourceStructFieldsVectorUnavailable{})};return NewSourceAdtClause(x.Name,v,info()),true}
        return NewAdtClause(x.Name,x.Args,info()),true
    case *MethodBody:
        if sourceWriterMethodBodyMarked(x){
            if !sourceWriterMethodBodySeqnKnown(x){panic(sourceDesugarResultVectorUnavailable{})}
            decls,known:=sourceWriterNodeVector(x.sourceWriterDecls,x,x.Decls);if !known{panic(sourceDesugarResultVectorUnavailable{})}
            post,known:=sourceWriterNodeVector(x.sourceWriterPost,x,x.Postprocessing);if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceWriterMethodBody(decls,x.Seqn,post,info()),true
        }
        return NewMethodBody(x.Decls,x.Seqn,x.Postprocessing,info()),true
    case *SpecImplementationProof:return NewSpecImplementationProof(x.Closure,x.Spec,x.Body,x.Pres,x.Posts,info()),true
    case *PatternMatchCaseExp:return NewPatternMatchCaseExp(x.MExp,x.Exp,info()),true
    case *PatternMatchAss:return NewPatternMatchAss(x.Exp,x.Cases,x.Default,info()),true
    case *PatternMatchCaseAss:return NewPatternMatchCaseAss(x.MExp,x.Ass,info()),true
    case *PatternMatchCaseStmt:return NewPatternMatchCaseStmt(x.MExp,x.Body,info()),true
    case *MatchValue:return NewMatchValue(x.Exp,info()),true
    case *MatchBindVar:return NewMatchBindVar(x.Name,x.Typ,info()),true
    case *MatchAdt:return NewMatchAdt(x.Clause,x.Expr,info()),true
    case *MatchWildcard:return NewMatchWildcard(info()),true
    case *SepAnd:return NewSepAnd(x.Left,x.Right,info()),true
    case *ExprAssertion:return NewExprAssertion(x.Exp,info()),true
    case *Implication:return NewImplication(x.Left,x.Right,info()),true
    case *ItfMethodWildcardMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return recreateSourceTerminationMeasure(x,info)}
        return NewItfMethodWildcardMeasure(x.Cond,info()),true
    case *NonItfMethodWildcardMeasure:
        if ScopedSourceTerminationMeasureMarked(x){return recreateSourceTerminationMeasure(x,info)}
        return NewNonItfMethodWildcardMeasure(x.Cond,info()),true
    case *FPredicateAccess:
        if x.ScopedSourcePredicateArgsMarked(){v,known:=x.ScopedSourcePredicateArgs();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceFPredicateAccess(x.Pred,v,info()),true}
        return NewFPredicateAccess(x.Pred,x.Args,info()),true
    case *MPredicateAccess:
        if x.ScopedSourcePredicateArgsMarked(){v,known:=x.ScopedSourcePredicateArgs();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceMPredicateAccess(x.Recv,x.Pred,v,info()),true}
        return NewMPredicateAccess(x.Recv,x.Pred,x.Args,info()),true
    case *MemoryPredicateAccess:return NewMemoryPredicateAccess(x.Arg,info()),true
    case *Let:return NewLet(x.Left,x.Right,x.In,info()),true
    case *Trigger:
        if x.ScopedSourceTriggerExprsMarked(){v,known:=x.ScopedSourceTriggerExprs();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceTrigger(v,info()),true}
        return NewTrigger(x.Exprs,info()),true
    case *SepForall:
        if x.ScopedSourceQuantifierMarked(){f,known:=x.ScopedSourceQuantifierFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceSepForall(f,x.Body,info()),true}
        return NewSepForall(x.Vars,x.Triggers,x.Body,info()),true
    case *MagicWand:return NewMagicWand(x.Left,x.Right,info()),true
    case *PredExprInstance:return NewPredExprInstance(x.Base,x.Args,info()),true
    case *LocalVar:return NewLocalVar(x.Id,x.Typ,info()),true
    case *GlobalVar:return NewGlobalVar(x.Name,x.Typ,info()),true
    case *FunctionProxy:return NewFunctionProxy(x.Name,info()),true
    case *MethodProxy:return NewMethodProxy(x.Name,x.UniqueName,info()),true
    case *DomainFuncProxy:return NewDomainFuncProxy(x.Name,x.DomainName,info()),true
    case *AdtClauseProxy:return NewAdtClauseProxy(x.Name,x.AdtName,info()),true
    case *FunctionLitProxy:return NewFunctionLitProxy(x.Name,info()),true
    case *FPredicateProxy:return NewFPredicateProxy(x.Name,info()),true
    case *MPredicateProxy:return NewMPredicateProxy(x.Name,x.UniqueName,info()),true
    case *LabelProxy:return NewLabelProxy(x.Name,info()),true
    case *GlobalVarProxy:return NewGlobalVarProxy(x.Name,x.UniqueName,info()),true
    case *PatternMatchExp:return NewPatternMatchExp(x.Exp,x.Typ,x.Cases,x.Default,info()),true
    case *PureLet:return NewPureLet(x.Left,x.Right,x.In,info()),true
    case *Old:return NewOld(x.Operand,info()),true
    case *Conditional:return NewConditional(x.Cond,x.Thn,x.Els,x.Typ,info()),true
    case *PureForall:
        if x.ScopedSourceQuantifierMarked(){f,known:=x.ScopedSourceQuantifierFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourcePureForall(f,x.Body,info()),true}
        return NewPureForall(x.Vars,x.Triggers,x.Body,info()),true
    case *Exists:
        if x.ScopedSourceQuantifierMarked(){f,known:=x.ScopedSourceQuantifierFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceExists(f,x.Body,info()),true}
        return NewExists(x.Vars,x.Triggers,x.Body,info()),true
    case *FractionalPerm:return NewFractionalPerm(x.Left,x.Right,info()),true
    case *CurrentPerm:return NewCurrentPerm(x.Acc,info()),true
    case *PermMinus:return NewPermMinus(x.Exp,info()),true
    case *PermAdd:return NewPermAdd(x.Left,x.Right,info()),true
    case *PermSub:return NewPermSub(x.Left,x.Right,info()),true
    case *PermMul:return NewPermMul(x.Left,x.Right,info()),true
    case *PermDiv:return NewPermDiv(x.Left,x.Right,info()),true
    case *TypeOf:return NewTypeOf(x.Exp,info()),true
    case *ToInterface:return NewToInterface(x.Exp,x.Typ,info()),true
    case *PointerTExpr:return NewPointerTExpr(x.Elems,info()),true
    case *DefinedTExpr:return NewDefinedTExpr(x.Name,info()),true
    case *BoolTExpr:return NewBoolTExpr(info()),true
    case *StringTExpr:return NewStringTExpr(info()),true
    case *Float32TExpr:return NewFloat32TExpr(info()),true
    case *Float64TExpr:return NewFloat64TExpr(info()),true
    case *IntTExpr:return NewIntTExpr(x.Kind,info()),true
    case *StructTExpr:return NewStructTExpr(x.Fields,info()),true
    case *ArrayTExpr:return NewArrayTExpr(x.Length,x.Elems,info()),true
    case *SliceTExpr:return NewSliceTExpr(x.Elems,info()),true
    case *MapTExpr:return NewMapTExpr(x.Keys,x.Elems,info()),true
    case *PermTExpr:return NewPermTExpr(info()),true
    case *SequenceTExpr:return NewSequenceTExpr(x.Elems,info()),true
    case *SetTExpr:return NewSetTExpr(x.Elems,info()),true
    case *MultisetTExpr:return NewMultisetTExpr(x.Elems,info()),true
    case *MathMapTExpr:return NewMathMapTExpr(x.Keys,x.Elems,info()),true
    case *OptionTExpr:return NewOptionTExpr(x.Elems,info()),true
    case *TupleTExpr:return NewTupleTExpr(x.Elems,info()),true
    case *OptionNone:return NewOptionNone(x.Elem,info()),true
    case *OptionSome:return NewOptionSome(x.Exp,info()),true
    case *OptionGet:return NewOptionGet(x.Exp,info()),true
    case *Multiplicity:return NewMultiplicity(x.Left,x.Right,info()),true
    case *Length:return NewLength(x.Exp,info()),true
    case *Capacity:return NewCapacity(x.Exp,info()),true
    case *SequenceAppend:return NewSequenceAppend(x.Left,x.Right,x.Typ,info()),true
    case *Union:return NewUnion(x.Left,x.Right,x.Typ,info()),true
    case *Intersection:return NewIntersection(x.Left,x.Right,x.Typ,info()),true
    case *SetMinus:return NewSetMinus(x.Left,x.Right,x.Typ,info()),true
    case *PureFunctionCall:
        if x.ScopedSourceCallArgsMarked(){v,known:=x.ScopedSourceCallArgs();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourcePureFunctionCall(x.Func,v,x.Typ,x.Reveal,info()),true}
        return NewPureFunctionCall(x.Func,x.Args,x.Typ,x.Reveal,info()),true
    case *PureMethodCall:
        if x.ScopedSourceCallArgsMarked(){v,known:=x.ScopedSourceCallArgs();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourcePureMethodCall(x.Recv,x.Meth,v,x.Typ,x.Reveal,info()),true}
        return NewPureMethodCall(x.Recv,x.Meth,x.Args,x.Typ,x.Reveal,info()),true
    case *PureClosureCall:return NewPureClosureCall(x.Closure,x.Args,x.Spec,x.Typ,info()),true
    case *DomainFunctionCall:
        if x.ScopedSourceCallArgsMarked(){v,known:=x.ScopedSourceCallArgs();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceDomainFunctionCall(x.Func,v,x.Typ,info()),true}
        return NewDomainFunctionCall(x.Func,x.Args,x.Typ,info()),true
    case *Ref:return NewRef(x.Ref,x.Typ,info()),true
    case *AdtDestructor:return NewAdtDestructor(x.Base,x.Field,info()),true
    case *AdtDiscriminator:return NewAdtDiscriminator(x.Base,x.Clause,info()),true
    case *Add:return NewAdd(x.Left,x.Right,info()),true
    case *Sub:return NewSub(x.Left,x.Right,info()),true
    case *Mul:return NewMul(x.Left,x.Right,info()),true
    case *Mod:return NewMod(x.Left,x.Right,info()),true
    case *Div:return NewDiv(x.Left,x.Right,info()),true
    case *BitAnd:return NewBitAnd(x.Left,x.Right,info()),true
    case *BitOr:return NewBitOr(x.Left,x.Right,info()),true
    case *BitXor:return NewBitXor(x.Left,x.Right,info()),true
    case *BitClear:return NewBitClear(x.Left,x.Right,info()),true
    case *BitNeg:return NewBitNeg(x.Op,info()),true
    case *Conversion:return NewConversion(x.NewType,x.Expr,info()),true
    case *DfltVal:return NewDfltVal(x.Typ,info()),true
    case *IntLit:return NewIntLit(x.V,x.Kind,x.Base,info()),true
    case *BoolLit:return NewBoolLit(x.B,info()),true
    case *StringLit:return NewStringLit(x.S,info()),true
    case *NilLit:return NewNilLit(x.Typ,info()),true
    case *FunctionLit:
        if x.ScopedSourceImpureMarked(){
            f,captured,known:=x.ScopedSourceImpureFunctionLitFields();if !known{panic(sourceDesugarResultVectorUnavailable{})}
            return NewSourceImpureFunctionLit(x.Name,captured,f,info()),true
        }
        return NewFunctionLit(x.Name,x.Args,x.Captured,x.Results,x.Pres,x.Posts,x.TerminationMeasures,x.BackendAnnotations,x.Body,info()),true
    case *PureFunctionLit:
        if x.ScopedSourcePureMarked(){f,captured,known:=x.ScopedSourcePureFunctionLitFields();if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourcePureFunctionLit(x.Name,captured,f,info()),true}
        return nil,false
    case *ClosureImplements:return NewClosureImplements(x.Closure,x.Spec,info()),true
    case *ClosureObject:return NewClosureObject(x.Func,x.Typ,info()),true
    case *FunctionObject:return NewFunctionObject(x.Func,x.Typ,info()),true
    case *MethodObject:return NewMethodObject(x.Recv,x.Meth,x.Typ,info()),true
    case *NewMapLit:
        if x.sourceLiteralMapEntries!=nil{v,known:=sourceLiteralMapVector(x.sourceLiteralMapEntries,x,x.Entries);if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceNewMapLit(x.Target,x.Keys,x.Values,v,info()),true}
        return nil,false
    case *MathMapLit:
        if x.sourceLiteralMapEntries!=nil{v,known:=sourceLiteralMapVector(x.sourceLiteralMapEntries,x,x.Entries);if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceMathMapLit(x.Keys,x.Values,v,info()),true}
        return nil,false
    case *SetLit:
        if x.sourceLiteralExprs!=nil{v,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Exprs);if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceSetLit(x.MemberType,v,info()),true}
        return nil,false
    case *MultisetLit:
        if x.sourceLiteralExprs!=nil{v,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Exprs);if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceMultisetLit(x.MemberType,v,info()),true}
        return nil,false
    case *Slice:return NewSlice(x.Base,x.Low,x.High,x.Max,x.BaseUnderlyingType,info()),true
    case *StructLit:
        if x.sourceLiteralExprs!=nil{v,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Args);if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceStructLit(x.Typ,v,info()),true}
        return NewStructLit(x.Typ,x.Args,info()),true
    case *AdtConstructorLit:
        if x.sourceLiteralExprs!=nil{v,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Args);if !known{panic(sourceDesugarResultVectorUnavailable{})};return NewSourceAdtConstructorLit(x.Typ,x.Clause,v,info()),true}
        return NewAdtConstructorLit(x.Typ,x.Clause,x.Args,info()),true
    default:return nil,false
    }
}

// FormattedShort mirrors the source Node lazy formatter on selected
// constructor owners using the single actual short printer occurrence.
func FormattedShort(n Node)string{
    if state,ok:=selectedSourceNodeLazy(n);ok{
        return state.short.get(&state.monitor,func()string{return sourceInternalPrinters().short.FormatNode(n)})
    }
    return sourceInternalPrinters().short.FormatNode(n)
}
