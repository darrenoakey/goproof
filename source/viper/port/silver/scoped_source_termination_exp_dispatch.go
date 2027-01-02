// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ExpTransformer.scala29–173 actual ordered selected dispatcher.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationTransformBinary(b *ExpTransformerBase,x BinExp,c sourceTerminationExpressionContext,inhale bool,next sourceTerminationTransformExp)(Stmt,bool){
 l,k:=next(x.Left(),c,inhale);if !k{return nil,false}
 r,k:=next(x.Right(),c,inhale);if !k{return nil,false}
 // Original fresh pure boolean Strategy always runs, even if right
 // termination statement later proves structurally empty.
 pure,k:=sourceTerminationPureBoolean(b,c,x.Left());if !k{return nil,false}
 empty,k:=sourceTerminationIsEmptyStatement(r);if !k{return nil,false}
 var right Stmt
 if empty{right=actualSourceParsedEmptyStmt()}else{
    switch x.(type){
    case *Or:
       condition:=NewNot(pure,NoPosition,NoInfo,NoTrafos)
       thn,k:=sourceTerminationProofBlock(r);if !k{return nil,false}
       right=NewIf(condition,thn,actualSourceParsedEmptyStmt(),NoPosition,NoInfo,NoTrafos)
    case *And,*Implies:
       thn,k:=sourceTerminationProofBlock(r);if !k{return nil,false}
       right=NewIf(pure,thn,actualSourceParsedEmptyStmt(),NoPosition,NoInfo,NoTrafos)
    default:right,k=sourceTerminationProofBlock(r);if !k{return nil,false}
    }
 }
 return sourceTerminationProofBlock(l,right)
}
func sourceTerminationGenericAppArgs(e FuncLikeApp)(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 switch x:=e.(type){
 case *FuncApp:return sourceProgramFunctionAppArgs(x)
 case *BackendFuncApp:
    a,k:=sourceBackendAppFields(x);if !k{return no,false};return SourceDomainSeqList(a.args),true
 case *DomainFuncApp:
    a,_,k:=sourcePrettyDomainAppArgs(x);return a,k
 case UnExp:
    // Original UnExp.args same retained lazy List(exp).
    v,k:=sourceTerminationUnaryArgs(x);return SourceDomainSeqList(v),k
 default:return no,false
 }
}
func sourceTerminationTransformApp(e FuncLikeApp,c sourceTerminationExpressionContext,next sourceTerminationTransformExp)(Stmt,bool){
 args,k:=sourceTerminationGenericAppArgs(e);if !k{return nil,false}
 stmts,k:=sourceLibrarySeqMap(args,func(a Exp)(Stmt,bool){return next(a,c,false)});if !k{return nil,false}
 return sourceTerminationProofSeqnFamilies(stmts,SourceDomainSeqList(sourcewriterlist.Nil[Declaration]()),NoPosition,NoInfo,NoTrafos)
}
func sourceTerminationTransformExpression(tr *Trafo,e Exp,c sourceTerminationExpressionContext,inhale bool)(Stmt,bool){
 if tr==nil||c==nil||!sourceTerminationProductKnown(e){return nil,false}
 if _,k:=sourceTrafoFields(tr);!k{return nil,false}
 next:=func(e Exp,c sourceTerminationExpressionContext,inhale bool)(Stmt,bool){return sourceTerminationTransformExpression(tr,e,c,inhale)}
 if app,k:=e.(*FuncApp);k{if fc,k:=c.(*FContext);k{return sourceTerminationFunctionCallCheck(&tr.FunctionCheckBase,app,fc,next)}}
 // Actual FunctionCheck fallback super, then original ExpTransformer
 // matched in order, not classification by purity or symbol names.
 b:=&tr.ExpTransformerBase
 if x,k:=e.(*And);k&&inhale{return sourceTerminationTransformStructured(b,x,c,inhale,next)}
 switch x:=e.(type){
 case *CondExp:return sourceTerminationTransformDirect(b,x,c,inhale,next)
 case *Unfolding,*Applying:return sourceTerminationTransformStructured(b,e,c,inhale,next)
 case *InhaleExhaleExp,*Let:return sourceTerminationTransformDirect(b,e,c,inhale,next)
 case BinExp:return sourceTerminationTransformBinary(b,x,c,inhale,next)
 case Literal,AbstractLocalVar,AbstractConcretePerm,*WildcardPerm,*EpsilonPerm,*CurrentPerm,LocationAccess,AccessPredicate:
    return sourceTerminationTransformDirect(b,e,c,inhale,next)
 case *Forall,*ForPerm,*Exists:return sourceTerminationTransformQuantified(b,e,c,inhale,next)
 case FuncLikeApp:return sourceTerminationTransformApp(x,c,next)
 case ExtensionExp:return nil,false // original formatter/report callback held
 default:
    // Actual immediate subExps collect on original same Lazy, then full List.map.
    subs,k:=sourceParsedExpSubExps(e);if !k{return nil,false}
    ss,k:=sourcewriterlist.MapQualified(subs,func(a Exp)(Stmt,bool){return next(a,c,false)});if !k{return nil,false}
    return sourceTerminationProofSeqn(ss,sourcewriterlist.Nil[Declaration](),NoPosition,NoInfo,NoTrafos)
 }
}
