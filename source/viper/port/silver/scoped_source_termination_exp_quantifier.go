// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ExpTransformer.scala138–165 quantified selected List scope.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationFreshDecls(mapping SourceDomainSeq[*sourceTerminationFreshDeclPair])(SourceDomainSeq[Declaration],bool){
 var no SourceDomainSeq[Declaration]
 decls,k:=sourceLibrarySeqMap(mapping,func(p *sourceTerminationFreshDeclPair)(*LocalVarDecl,bool){if p==nil||p.new==nil||p.new.Self()!=p.new{return nil,false};return p.new,true});if !k{return no,false}
 return sourceDomainCovariant[*LocalVarDecl,Declaration](decls)
}
func sourceTerminationTransformQuantified(b *ExpTransformerBase,e Exp,c sourceTerminationExpressionContext,inhale bool,next sourceTerminationTransformExp)(Stmt,bool){
 if _,k:=sourceExpTransformerFields(b);!k||!sourceTerminationProductKnown(e)||c==nil||next==nil{return nil,false}
 switch q:=e.(type){
 case *Forall:
    vars,k:=sourceFreeQuantifierVariables(q);if !k{return nil,false}
    fresh,k:=sourceTerminationSubstituteFreshVars(b,vars,q.Exp(),sourceTerminationSanitize);if !k{return nil,false}
    statement,k:=next(fresh.expression,c,inhale);if !k{return nil,false}
    stmts:=sourcewriterlist.Literal(statement)
    locals,k:=sourceTerminationFreshDecls(fresh.mapping);if !k{return nil,false}
    return sourceTerminationProofSeqnFamilies(SourceDomainSeqList(stmts),locals,q.Pos(),q.Info(),q.ErrT())
 case *ForPerm:
    fields,k:=sourceForPermFields(q);if !k{return nil,false}
    fresh,k:=sourceTerminationSubstituteFreshVars(b,SourceDomainSeqList(fields.vars),q.Exp(),sourceTerminationSanitize);if !k{return nil,false}
    resource,k:=sourceTerminationApplySubstitution(fresh.mapping,q.Resource(),sourceTerminationSanitize);if !k{return nil,false}
    res,k:=resource.(ResourceAccess);if !k{return nil,false}
    statement,k:=next(fresh.expression,c,inhale);if !k{return nil,false}
    kill:=NewInhale(NewFalseLit(e.Pos(),e.Info(),e.ErrT()),e.Pos(),e.Info(),e.ErrT())
    thn,k:=sourceTerminationProofSeqn(sourcewriterlist.Literal[Stmt](statement,kill),sourcewriterlist.Nil[Declaration](),e.Pos(),e.Info(),e.ErrT());if !k{return nil,false}
    current:=NewCurrentPerm(res,e.Pos(),e.Info(),e.ErrT())
    none:=NewNoPerm(e.Pos(),e.Info(),e.ErrT())
    ifCond:=NewGtCmp(current,none,e.Pos(),e.Info(),e.ErrT())
    ifStmt:=NewIf(ifCond,thn,actualSourceParsedEmptyStmt(),e.Pos(),e.Info(),e.ErrT())
    stmts:=sourcewriterlist.Literal[Stmt](ifStmt)
    locals,k:=sourceTerminationFreshDecls(fresh.mapping);if !k{return nil,false}
    return sourceTerminationProofSeqnFamilies(SourceDomainSeqList(stmts),locals,e.Pos(),e.Info(),e.ErrT())
 case *Exists:
    vars,k:=sourceFreeQuantifierVariables(q);if !k{return nil,false}
    fresh,k:=sourceTerminationSubstituteFreshVars(b,vars,q.Exp(),sourceTerminationSanitize);if !k{return nil,false}
    inhaleWitnesses:=NewInhale(fresh.expression,q.Pos(),q.Info(),q.ErrT())
    statement,k:=next(fresh.expression,c,inhale);if !k{return nil,false}
    stmts:=sourcewriterlist.Literal[Stmt](inhaleWitnesses,statement)
    locals,k:=sourceTerminationFreshDecls(fresh.mapping);if !k{return nil,false}
    return sourceTerminationProofSeqnFamilies(SourceDomainSeqList(stmts),locals,q.Pos(),q.Info(),q.ErrT())
 default:return nil,false
 }
}
