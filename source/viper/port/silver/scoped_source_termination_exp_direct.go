// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ExpTransformer.scala direct selected transformExp branches.
// Recursion callback is actual most-derived trait dispatch, not native.
package silver
import("gobra-direct/viper/deps/sourcewriterlist")
type sourceTerminationTransformExp func(Exp,sourceTerminationExpressionContext,bool)(Stmt,bool)
func sourceTerminationProofSeqn(stmts sourcewriterlist.List[Stmt],decls sourcewriterlist.List[Declaration],pos Position,info Info,err ErrorTrafo)(*Seqn,bool){
 return newSourceParsedSeqn(sourceParsedSeqnFields{statements:stmts,declarations:decls},pos,info,err)
}
func sourceTerminationProofBlock(stmts ...Stmt)(*Seqn,bool){
 return sourceTerminationProofSeqn(sourcewriterlist.Literal(stmts...),sourcewriterlist.Nil[Declaration](),NoPosition,NoInfo,NoTrafos)
}
func sourceTerminationIsEmptyStatement(stmt Stmt)(bool,bool){
 if !sourcePureFunctionNodeOwned(stmt){return false,false}
 if s,ok:=stmt.(*Seqn);ok{
   f,k:=sourceTerminationSeqnAnyFields(s);if !k{return false,false}
   known:=true;empty:=sourceLibrarySeqForall(f.statements,func(x Stmt)bool{
      e,k:=sourceTerminationIsEmptyStatement(x);known=k;return k&&e
   });return empty,known
 }
 return false,true
}
func sourceTerminationTransformDirect(b *ExpTransformerBase,e Exp,c sourceTerminationExpressionContext,inhale bool,next sourceTerminationTransformExp)(Stmt,bool){
 if _,k:=sourceExpTransformerFields(b);!k||!sourceTerminationProductKnown(e)||c==nil||next==nil{return nil,false}
 switch x:=e.(type){
 case *CondExp:
    cond,thn,els:=x.Cond(),x.Thn(),x.Els()
    cs,k:=next(cond,c,false);if !k{return nil,false}
    ts,k:=next(thn,c,inhale);if !k{return nil,false}
    es,k:=next(els,c,inhale);if !k{return nil,false}
    both,k:=sourceTerminationIsEmptyStatement(ts);if !k{return nil,false}
    if both{both,k=sourceTerminationIsEmptyStatement(es);if !k{return nil,false}}
    var branch Stmt
    if both{branch=actualSourceParsedEmptyStmt()}else{
       t,k:=sourceTerminationProofBlock(ts);if !k{return nil,false}
       f,k:=sourceTerminationProofBlock(es);if !k{return nil,false}
       branch=NewIf(cond,t,f,NoPosition,NoInfo,NoTrafos)
    }
    stmts:=sourcewriterlist.Literal[Stmt](cs,branch)
    return sourceTerminationProofSeqn(stmts,sourcewriterlist.Nil[Declaration](),NoPosition,NoInfo,NoTrafos)
 case *InhaleExhaleExp:
    i,k:=next(x.In(),c,inhale);if !k{return nil,false}
    ex,k:=next(x.Ex(),c,inhale);if !k{return nil,false}
    option,k:=c.sourceConditionInEx();if !k||!option.Known(){return nil,false}
    if option.IsDefined(){
       d:=option.Get();if d==nil||d.Self()!=d{return nil,false};v:=d.LocalVar()
       t,k:=sourceTerminationProofBlock(i);if !k{return nil,false}
       f,k:=sourceTerminationProofBlock(ex);if !k{return nil,false}
       return NewIf(v,t,f,NoPosition,NoInfo,NoTrafos),true
    }
    return sourceTerminationProofBlock(i,ex)
 case *Let:
    bound,k:=next(x.Exp(),c,false);if !k{return nil,false}
    d:=x.Variable();if d==nil||d.Self()!=d{return nil,false}
    equal:=NewEqCmp(d.LocalVar(),x.Exp(),NoPosition,NoInfo,NoTrafos)
    inhaleEq:=NewInhale(equal,NoPosition,NoInfo,NoTrafos)
    body,k:=next(x.Body(),c,inhale);if !k{return nil,false}
    empty,k:=sourceTerminationIsEmptyStatement(body);if !k{return nil,false}
    var bodyCheck Stmt
    if empty{bodyCheck=actualSourceParsedEmptyStmt()}else{
       stmts:=sourcewriterlist.Literal[Stmt](inhaleEq,body)
       decls:=sourcewriterlist.Literal[Declaration](d)
       bodyCheck,k=sourceTerminationProofSeqn(stmts,decls,NoPosition,NoInfo,NoTrafos);if !k{return nil,false}
    }
    return sourceTerminationProofBlock(bound,bodyCheck)
 // Original ordered leaf cases, no recursion or metadata demand.
 case Literal:return actualSourceParsedEmptyStmt(),true
 case AbstractLocalVar:return actualSourceParsedEmptyStmt(),true
 case AbstractConcretePerm:return actualSourceParsedEmptyStmt(),true
 case *WildcardPerm:return actualSourceParsedEmptyStmt(),true
 case *EpsilonPerm:return actualSourceParsedEmptyStmt(),true
 case *CurrentPerm:return actualSourceParsedEmptyStmt(),true
 case LocationAccess:return actualSourceParsedEmptyStmt(),true
 case AccessPredicate:
    if _,earlier:=e.(BinExp);earlier{return nil,false} // earlier actual BinExp branch held
    p,k:=next(x.Perm(),c,false);if !k{return nil,false}
    i:=NewInhale(x,x.Pos(),NoInfo,NoTrafos)
    return sourceTerminationProofBlock(p,i)
 default:return nil,false
 }
}
