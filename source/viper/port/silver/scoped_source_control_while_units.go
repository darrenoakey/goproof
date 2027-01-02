// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Gobra ViperWriter.scala163–177,334–343 actual no-body CodeSum
// and seqnUnit/seqnUnits constructors; retained source Vector0/1.
// Not the existing with-body CodeSum layout or general Seqn provenance.
package silver

// Actual CodeSum.asStatement without body ALWAYS constructs Seqn of
// mapped Code Vector and retained Local declaration Vector. Positive
// Code map output has a fresh Vector1, empty is canonical Vector0.
// No appended synthetic Stmt; no ordinary native slice admission.
func ScopedSourceCodeSumUnitSeqn(code []Stmt,locals ScopedSourceOutlineDeclVector)(*Seqn,bool){
    if len(code)>32||!locals.MatchesLocalDecls(locals.values){return nil,false}
    for _,stmt:=range code{if !scopedSourceOutlineCodeElementAdmitted(stmt){return nil,false}}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(code)),append([]Stmt(nil),code...)}
    seqn:=NewSeqn(append([]Stmt(nil),code...),append([]Declaration(nil),locals.values...),NoPosition,NoInfo,NoTrafos)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,locals,scopedSourceOutlineCodeSumUnit}
    return seqn,true
}
func scopedSourceCodeSumUnitBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineCodeSumUnit||!v.declarations.MatchesLocalDecls(seqn.scopedSeqnDeclarations){return false}
    for _,stmt:=range v.statements.values{if !scopedSourceOutlineCodeElementAdmitted(stmt){return false}}
    return true
}
func ScopedSourceCodeSumUnitAdmitted(stmt Stmt)bool{
    seqn,ok:=stmt.(*Seqn)
    return ok&&scopedSourceCodeSumUnitBound(seqn)
}

// Actual CodeLevel.seqnUnits: sequence(ws.map(seqnUnit)).map
// construct outer Seqn of the result Vector and canonical empty Vector
// declarations, with separate source site from ordinary seqns.
func ScopedSourceControlSeqnUnitsSeqn(stmts []Stmt)(*Seqn,bool){
    if len(stmts)>32{return nil,false}
    for _,stmt:=range stmts{if !ScopedSourceCodeSumUnitAdmitted(stmt){return nil,false}}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(stmts)),append([]Stmt(nil),stmts...)}
    declarations:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn(append([]Stmt(nil),stmts...),nil,NoPosition,NoInfo,NoTrafos)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineControlSeqnUnits}
    return seqn,true
}
func scopedSourceControlSeqnUnitsBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineControlSeqnUnits||v.declarations.id!=scopedSourceOutlineVector0||len(v.declarations.values)!=0{return false}
    for _,stmt:=range v.statements.values{if !ScopedSourceCodeSumUnitAdmitted(stmt){return false}}
    return true
}
func ScopedSourceControlSeqnUnitsAdmitted(stmt Stmt)bool{
    seqn,ok:=stmt.(*Seqn)
    return ok&&scopedSourceControlSeqnUnitsBound(seqn)
}

// Actual ViperUtil.nop at the While cpost else branch: one fresh
// Seqn with two canonical Vector0s and the original While metadata.
// Distinct site, not an arbitrary empty native Seqn.
func ScopedSourceControlWhileNop(pos Position,info Info,trafo ErrorTrafo)*Seqn{
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineVector0,nil}
    declarations:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn(nil,nil,pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineControlWhileNop}
    return seqn
}
func scopedSourceControlWhileNopBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    return v.site==scopedSourceOutlineControlWhileNop&&v.statements.id==scopedSourceOutlineVector0&&
        v.declarations.id==scopedSourceOutlineVector0&&len(v.statements.values)==0&&len(v.declarations.values)==0
}

// Original cpost If(vCond, vu.toSeq(cpre), vu.nop(...)).
// Its already evaluated cpre is an actual no-body unit Seqn and
// toSeq returns that original identity. Retain the different branch
// roles at this exact source site.
func ScopedSourceNewControlWhilePostIf(cond Exp,thn,els *Seqn,pos Position,info Info,trafo ErrorTrafo)(*If,bool){
    if !scopedSourceOutlineLabelNode(cond)||!scopedSourceCodeSumUnitBound(thn)||!scopedSourceControlWhileNopBound(els){return nil,false}
    stmt:=NewIf(cond,thn,els,pos,info,trafo)
    stmt.sourceOutlineIf=&scopedSourceOutlineIfOwner{stmt,cond,thn,els,true}
    return stmt,true
}
