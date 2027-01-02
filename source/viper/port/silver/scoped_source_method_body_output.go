// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected ControlEncoding.scala22–38 and ViperUtil.seqn,
// CodeLevel.block. The three constructor sites are distinct from
// ordinary ControlBlock and Outline writer wrappers.
package silver

// Actual Writer.sequence result Vector then :+ the exact returnLabel.
// Selected fitting Vector0/1 result only; original label is retained.
func ScopedSourceMethodBodyReturnSeqn(body []Stmt,returnLabel *Label,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if len(body)>=32||!ScopedSourceMethodReturnLabelBound(returnLabel){return nil,false}
    for _,stmt:=range body{if !scopedSourceControlBodyChildAdmitted(stmt){return nil,false}}
    mapped:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(body)),append([]Stmt(nil),body...)}
    out:=append(append([]Stmt(nil),mapped.values...),returnLabel)
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(out)),out}
    decls:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn(append([]Stmt(nil),out...),nil,pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,decls,scopedSourceOutlineMethodBodyReturnSeqn}
    return seqn,true
}
func scopedSourceMethodBodyReturnSeqnBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineMethodBodyReturnSeqn||v.declarations.id!=scopedSourceOutlineVector0||len(v.statements.values)==0{return false}
    end:=len(v.statements.values)-1
    label,ok:=v.statements.values[end].(*Label)
    if !ok||!ScopedSourceMethodReturnLabelBound(label){return false}
    for _,stmt:=range v.statements.values[:end]{if !scopedSourceControlBodyChildAdmitted(stmt){return false}}
    return true
}
// Actual vBody +: vPostprocessing, followed by vu.seqn. Retain the
// actual MethodBodySeqn producer and completed postprocessing order.
func ScopedSourceMethodBodyInnerSeqn(body Stmt,post []Stmt,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    vBody,ok:=body.(*Seqn)
    if !ok||!scopedSourceMethodBodyReturnSeqnBound(vBody)||len(post)>=32{return nil,false}
    for _,stmt:=range post{if !scopedSourceControlBodyChildAdmitted(stmt){return nil,false}}
    mapped:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(post)),append([]Stmt(nil),post...)}
    out:=make([]Stmt,len(post)+1)
    out[0]=body
    copy(out[1:],mapped.values)
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(out)),out}
    decls:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn(append([]Stmt(nil),out...),nil,pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,decls,scopedSourceOutlineMethodBodyInner}
    return seqn,true
}
func ScopedSourceMethodBodyInnerAdmitted(stmt Stmt)bool{
    seqn,ok:=stmt.(*Seqn)
    if !ok||!scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineMethodBodyInner||v.declarations.id!=scopedSourceOutlineVector0||len(v.statements.values)==0{return false}
    body,ok:=v.statements.values[0].(*Seqn)
    if !ok||!scopedSourceMethodBodyReturnSeqnBound(body){return false}
    for _,stmt:=range v.statements.values[1:]{if !scopedSourceControlBodyChildAdmitted(stmt){return false}}
    return true
}
// Actual MethodBody's CodeLevel.block: fresh singleton Vector(codeStmt),
// actual retained CodeSum global declaration Vector, original r metadata.
func ScopedSourceMethodBodyBlockSeqn(body Stmt,globals ScopedSourceOutlineDeclVector,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if !ScopedSourceMethodBodyInnerAdmitted(body)||!globals.MatchesGlobalDecls(globals.values){return nil,false}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(1),[]Stmt{body}}
    seqn:=NewSeqn([]Stmt{body},append([]Declaration(nil),globals.values...),pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,globals,scopedSourceOutlineMethodBodyBlock}
    return seqn,true
}
