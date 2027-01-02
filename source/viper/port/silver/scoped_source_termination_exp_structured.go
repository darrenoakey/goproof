// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ExpTransformer.scala26–89 selected structured cases.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationNondetDecl(b *ExpTransformerBase,e Exp)(*LocalVarDecl,bool){
 o,k:=sourceExpTransformerFields(b);if !k{return nil,false};tr,k:=o.self.(*Trafo);if !k{return nil,false}
 name,k:=sourceProgramManagerUniqueName(&tr.ProgramManagerBase,"b");if !k{return nil,false}
 return NewLocalVarDecl(name,Bool,e.Pos(),e.Info(),e.ErrT()),true
}
func sourceTerminationTransformStructured(b *ExpTransformerBase,e Exp,c sourceTerminationExpressionContext,inhale bool,next sourceTerminationTransformExp)(Stmt,bool){
 if _,k:=sourceExpTransformerFields(b);!k||!sourceTerminationProductKnown(e)||c==nil||next==nil{return nil,false}
 switch x:=e.(type){
 case *And:
    if !inhale{return nil,false} // original subsequent BinExp branch separate
    fst,snd:=x.Left(),x.Right()
    fstStmt,k:=next(fst,c,inhale);if !k{return nil,false}
    decl,k:=sourceTerminationNondetDecl(b,e);if !k{return nil,false}
    assumeFalse:=NewInhale(NewFalseLit(NoPosition,NoInfo,NoTrafos),NoPosition,NoInfo,NoTrafos)
    inhaleFst:=NewInhale(fst,NoPosition,NoInfo,NoTrafos)
    has,k:=sourceForPermExists(fst,func(n Node)bool{_,k:=n.(*InhaleExhaleExp);return k},make(map[Node]bool));if !k{return nil,false}
    var inhaleFstStmt Stmt=inhaleFst
    if has{
       cond,k:=c.sourceConditionInEx();if !k||!cond.Known(){return nil,false}
       if cond.IsDefined(){
          d:=cond.Get();if d==nil||d.Self()!=d{return nil,false};v:=d.LocalVar()
          t,k:=sourceTerminationProofBlock(inhaleFst);if !k{return nil,false}
          exp,k:=sourcePermissionView(fst,false);if !k{return nil,false}
          f,k:=sourceTerminationProofBlock(NewInhale(exp,NoPosition,NoInfo,NoTrafos));if !k{return nil,false}
          inhaleFstStmt=NewIf(v,t,f,NoPosition,NoInfo,NoTrafos)
       }
    }
    v:=decl.LocalVar()
    thenBranch,k:=sourceTerminationProofBlock(fstStmt,assumeFalse);if !k{return nil,false}
    elseBranch,k:=sourceTerminationProofBlock(inhaleFstStmt);if !k{return nil,false}
    fstIf:=NewIf(v,thenBranch,elseBranch,e.Pos(),e.Info(),e.ErrT())
    fstBlock,k:=sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](fstIf),sourcewriterlist.Literal[Declaration](decl),NoPosition,NoInfo,NoTrafos);if !k{return nil,false}
    sndStmt,k:=next(snd,c,inhale);if !k{return nil,false}
    return sourceTerminationProofBlock(fstBlock,sndStmt)
 case *Unfolding:
    acc,body:=x.Acc(),x.Body()
    perm,k:=next(acc.Perm(),c,false);if !k{return nil,false}
    unfoldBody,k:=next(body,c,inhale);if !k{return nil,false}
    unfold:=NewUnfold(acc,NoPosition,NoInfo,NoTrafos)
    decl,k:=sourceTerminationNondetDecl(b,e);if !k{return nil,false}
    assumeFalse:=NewInhale(NewFalseLit(NoPosition,NoInfo,NoTrafos),NoPosition,NoInfo,NoTrafos)
    empty,k:=sourceTerminationIsEmptyStatement(unfoldBody);if !k{return nil,false}
    var part Stmt
    if !empty{part,k=sourceTerminationProofBlock(unfold,unfoldBody);if !k{return nil,false}}else{part=actualSourceParsedEmptyStmt()}
    thenBranch,k:=sourceTerminationProofBlock(perm,part,assumeFalse);if !k{return nil,false}
    var elseBranch *Seqn
    if inhale{elseBranch,k=sourceTerminationProofBlock(NewInhale(e,e.Pos(),e.Info(),NoTrafos));if !k{return nil,false}}else{elseBranch=actualSourceParsedEmptyStmt()}
    both,k:=sourceTerminationIsEmptyStatement(perm);if !k{return nil,false}
    if both{both,k=sourceTerminationIsEmptyStatement(part);if !k{return nil,false}}
    if both{return elseBranch,true}
    v:=decl.LocalVar()
    ifStmt:=NewIf(v,thenBranch,elseBranch,NoPosition,NoInfo,NoTrafos)
    return sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](ifStmt),sourcewriterlist.Literal[Declaration](decl),NoPosition,NoInfo,NoTrafos)
 case *Applying:
    wand,body:=x.Wand(),x.Body()
    decl,k:=sourceTerminationNondetDecl(b,e);if !k{return nil,false}
    bodyStmt,k:=next(body,c,inhale);if !k{return nil,false}
    kill:=NewInhale(NewFalseLit(e.Pos(),e.Info(),e.ErrT()),e.Pos(),e.Info(),e.ErrT())
    apply:=NewApply(wand,e.Pos(),e.Info(),e.ErrT())
    thn,k:=sourceTerminationProofBlock(apply,bodyStmt,kill);if !k{return nil,false}
    ifStmt:=NewIf(decl.LocalVar(),thn,actualSourceParsedEmptyStmt(),e.Pos(),e.Info(),e.ErrT())
    return sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](ifStmt),sourcewriterlist.Literal[Declaration](decl),e.Pos(),e.Info(),e.ErrT())
 default:return nil,false
 }
}
