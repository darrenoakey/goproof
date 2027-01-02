// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Gobra ControlEncoding.scala65–82; Silver Statement.scala171;
// Scala StrictOptimizedIterableOps.unzip and Vector/Option knownSize.
// Actual selected ControlWhile source producer and distinct source
// body/outer Seqn sites. No arbitrary native invariant Vector or While.
package silver

// Actual vInvs Vector from the second builder result of source unzip.
// Native projections remain distinct from the retained source owner.
type ScopedSourceControlWhileInvariants struct{
    id *scopedSourceOutlineVectorId
    values []Exp
}
func(v ScopedSourceControlWhileInvariants)known()bool{
    if v.id==nil||len(v.values)>32||(len(v.values)==0)!=(v.id==scopedSourceOutlineVector0){return false}
    for _,e:=range v.values{if !scopedSourceOutlineLabelNode(e){return false}}
    return true
}
func(v ScopedSourceControlWhileInvariants)matches(values []Exp)bool{
    if !v.known()||len(v.values)!=len(values){return false}
    for i,e:=range v.values{if !scopedSourceOutlineLabelNode(values[i])||e!=values[i]{return false}}
    return true
}
func ScopedSourceMappedWhileInvariants(values []Exp)ScopedSourceControlWhileInvariants{
    if len(values)>32{return ScopedSourceControlWhileInvariants{}}
    for _,e:=range values{if !scopedSourceOutlineLabelNode(e){return ScopedSourceControlWhileInvariants{}}}
    return ScopedSourceControlWhileInvariants{scopedSourceOutlineMappedId(len(values)),append([]Exp(nil),values...)}
}

// Actual source vInvs ++ measure. The actual Writer.option result
// has knownSize zero (None) or one (Some). None retains Vector
// identity; Some fitting WIDTH creates a fresh Vector1. No claim
// about an arbitrary source Some identity or derived permission.
func(v ScopedSourceControlWhileInvariants)AppendMeasure(values []Exp,measure *Exp)(ScopedSourceControlWhileInvariants,[]Exp,bool){
    if !v.matches(values){return ScopedSourceControlWhileInvariants{},nil,false}
    if measure==nil{return v,values,true}
    if len(v.values)>=32||!scopedSourceOutlineLabelNode(*measure){return ScopedSourceControlWhileInvariants{},nil,false}
    out:=make([]Exp,len(v.values)+1)
    copy(out,v.values)
    out[len(v.values)]=*measure
    return ScopedSourceControlWhileInvariants{scopedSourceOutlineMappedId(len(out)),out},append([]Exp(nil),out...),true
}

type scopedSourceOutlineWhileOwner struct{
    owner *While
    cond Exp
    invariants ScopedSourceControlWhileInvariants
    body *Seqn
}
func scopedSourceControlWhilePostIfBound(stmt *If)bool{
    return scopedSourceControlIfBound(stmt)&&stmt.sourceOutlineIf.whilePost
}

// Actual vu.seqn(Vector(vBody,cpost,ipost))(metadata). Role-bound
// cpost and original ipre occurrence (ipost) are separate children.
func ScopedSourceControlWhileBodySeqn(body Stmt,cpost *If,ipost *Seqn,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if !ScopedSourceOutlineMemberBlockChildAdmitted(body)||!scopedSourceControlWhilePostIfBound(cpost)||!scopedSourceControlSeqnUnitsBound(ipost){return nil,false}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(3),[]Stmt{body,cpost,ipost}}
    declarations:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn([]Stmt{body,cpost,ipost},nil,pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineControlWhileBody}
    return seqn,true
}
func scopedSourceControlWhileBodyBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineControlWhileBody||len(v.statements.values)!=3||v.declarations.id!=scopedSourceOutlineVector0{return false}
    if !ScopedSourceOutlineMemberBlockChildAdmitted(v.statements.values[0]){return false}
    cpost,ok:=v.statements.values[1].(*If)
    if !ok||!scopedSourceControlWhilePostIfBound(cpost){return false}
    ipost,ok:=v.statements.values[2].(*Seqn)
    return ok&&scopedSourceControlSeqnUnitsBound(ipost)
}

func ScopedSourceNewControlWhile(cond Exp,invs []Exp,body *Seqn,retained ScopedSourceControlWhileInvariants,pos Position,info Info,trafo ErrorTrafo)(*While,bool){
    if !scopedSourceOutlineLabelNode(cond)||!retained.matches(invs)||!scopedSourceControlWhileBodyBound(body){return nil,false}
    stmt:=NewWhile(cond,append([]Exp(nil),invs...),body,pos,info,trafo)
    stmt.sourceOutlineWhile=&scopedSourceOutlineWhileOwner{stmt,cond,retained,body}
    return stmt,true
}
func ScopedSourceControlWhileAdmitted(stmt *While)bool{
    if stmt==nil||stmt.Self()!=stmt||stmt.sourceParsedWhile!=nil{return false}
    w:=stmt.sourceOutlineWhile
    return w!=nil&&w.owner==stmt&&w.cond==stmt.cond&&w.body==stmt.body&&
        scopedSourceOutlineLabelNode(stmt.cond)&&w.invariants.matches(stmt.invs)&&scopedSourceControlWhileBodyBound(stmt.body)
}

// Actual original vu.seqn(Vector(cpre,ipre,loop)). At this producer
// require original cpost.thn identity == cpre and ipost == ipre.
// A later structural rewrite may create separate changed occurrences;
// its own preserved source site must not re-impose initial aliasing.
func ScopedSourceControlWhileOuterSeqn(cpre Stmt,ipre *Seqn,loop *While,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    condPre,ok:=cpre.(*Seqn)
    if !ok||!scopedSourceCodeSumUnitBound(condPre)||!scopedSourceControlSeqnUnitsBound(ipre)||!ScopedSourceControlWhileAdmitted(loop){return nil,false}
    inner:=loop.body.sourceOutlineVectors.statements.values
    cpost:=inner[1].(*If)
    if cpost.thn!=condPre||inner[2]!=ipre{return nil,false}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(3),[]Stmt{condPre,ipre,loop}}
    declarations:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn([]Stmt{condPre,ipre,loop},nil,pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineControlWhileOuter}
    return seqn,true
}
func scopedSourceControlWhileOuterBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineControlWhileOuter||len(v.statements.values)!=3||v.declarations.id!=scopedSourceOutlineVector0{return false}
    cpre,ok:=v.statements.values[0].(*Seqn)
    if !ok||!scopedSourceCodeSumUnitBound(cpre){return false}
    ipre,ok:=v.statements.values[1].(*Seqn)
    if !ok||!scopedSourceControlSeqnUnitsBound(ipre){return false}
    loop,ok:=v.statements.values[2].(*While)
    return ok&&ScopedSourceControlWhileAdmitted(loop)
}
