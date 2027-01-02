// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual OutlinesImpl.scala85–88 source Seqn with positive statement
// Vector and mapped LocalVarDecl Vector, distinct generated body site.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
type scopedSourceOutlineGeneratedLower struct{
    self *Seqn
    stmts sourcewritervec.SourceWriterEffectVector[Stmt]
    decls sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
}
func ScopedSourceOutlineGeneratedLowerMarked(s *Seqn)bool{return s!=nil&&s.sourceOutlineGeneratedLower!=nil}
func ScopedSourceNewOutlineGeneratedLower(stmts sourcewritervec.SourceWriterEffectVector[Stmt],decls sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],pos Position,info Info,errT ErrorTrafo)(*Seqn,bool){
    if !sourcewritervec.SameCanonical(stmts,decls)||stmts.Len()==0{return nil,false}
    for i:=0;i<stmts.Len();i++{if !sourcePureFunctionNodeOwned(stmts.At(i)){return nil,false}}
    for i:=0;i<decls.Len();i++{if !sourcePureFunctionNodeOwned(decls.At(i)){return nil,false}}
    declarations,known:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](decls);if !known{return nil,false}
    s:=NewSeqn(stmts.Values(),declarations.Values(),pos,info,errT)
    s.sourceOutlineGeneratedLower=&scopedSourceOutlineGeneratedLower{self:s,stmts:stmts,decls:decls}
    _,_,known=ScopedSourceOutlineGeneratedLowerFields(s)
    return s,known
}
func ScopedSourceOutlineGeneratedLowerFields(s *Seqn)(sourcewritervec.SourceWriterEffectVector[Stmt],sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],bool){
    var ns sourcewritervec.SourceWriterEffectVector[Stmt]
    var nd sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
    if !ScopedSourceOutlineGeneratedLowerMarked(s)||s.Self()!=s||s.sourceOutlineVectors!=nil||s.sourceParsedSeqn!=nil||s.sourceDefaultMethodSeqn!=nil||s.sourceMethodBackAssignments!=nil{return ns,nd,false}
    o:=s.sourceOutlineGeneratedLower
    if o.self!=s||!sourcewritervec.SameCanonical(o.stmts,o.decls)||o.stmts.Len()==0||o.stmts.Len()!=len(s.ss)||o.decls.Len()!=len(s.scopedSeqnDeclarations){return ns,nd,false}
    for i,x:=range s.ss{if !sourcePureFunctionNodeOwned(x)||o.stmts.At(i)!=x{return ns,nd,false}}
    for i,x:=range s.scopedSeqnDeclarations{if !sourcePureFunctionNodeOwned(x)||o.decls.At(i)!=x{return ns,nd,false}}
    return o.stmts,o.decls,true
}
func ScopedSourceOutlineGeneratedLowerSubnodes(s *Seqn)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    stmts,decls,known:=ScopedSourceOutlineGeneratedLowerFields(s);if !known{return no,false}
    nodes,known:=sourcewritervec.CovariantView[Stmt,Node](stmts);if !known{return no,false}
    // Actual explicit declarations.collect LocalVarDecl: every
    // admitted member matches, a fresh collect Vec (canonical empty).
    collected,known:=sourcewritervec.Map(decls,func(d *LocalVarDecl)(Node,bool){return d,true})
    if !known{return no,false}
    return sourcewritervec.Concat(nodes,collected)
}
