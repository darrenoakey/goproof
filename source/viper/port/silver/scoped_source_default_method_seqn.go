// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected DefaultMethodEncoding.scala result-init cl.seqns and
// subsequent vu.seqn(Vector(init,core)) source constructor sites.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

type scopedSourceDefaultMethodSeqnSite uint8
const(
    scopedSourceDefaultMethodInit scopedSourceDefaultMethodSeqnSite=iota+1
    scopedSourceDefaultMethodBody
    scopedSourceDefaultMethodAssumeFalse
)
type scopedSourceDefaultMethodSeqn struct{
    owner *Seqn
    site scopedSourceDefaultMethodSeqnSite
    statements sourcewritervec.SourceWriterEffectVector[Stmt]
    declarations sourcewritervec.SourceWriterEffectVector[Declaration]
}
func sourceDefaultMethodSeqnFields(x *Seqn,site scopedSourceDefaultMethodSeqnSite)(sourcewritervec.SourceWriterEffectVector[Stmt],bool){
    var no sourcewritervec.SourceWriterEffectVector[Stmt]
    if x==nil||x.Self()!=x||x.sourceOutlineVectors!=nil||x.sourceParsedSeqn!=nil||x.sourceOutlineGeneratedLower!=nil||x.sourceMethodBackAssignments!=nil||x.sourceDefaultMethodSeqn==nil{return no,false}
    o:=x.sourceDefaultMethodSeqn
    if o.owner!=x||o.site!=site||!sourcewritervec.SameCanonical(o.statements,o.declarations)||o.declarations.Len()!=0||len(x.scopedSeqnDeclarations)!=0||o.statements.Len()!=len(x.ss){return no,false}
    for i,v:=range x.ss{if o.statements.At(i)!=v{return no,false}}
    return o.statements,true
}
func scopedSourceDefaultMethodBodyCoreAdmitted(core Stmt)bool{
    x,ok:=core.(*Seqn)
    if !ok||!scopedSourceOutlineSeqnBound(x){return false}
    v:=x.sourceOutlineVectors
    return v.site==scopedSourceOutlineMethodBodyBlock&&len(v.statements.values)==1&&
        ScopedSourceMethodBodyInnerAdmitted(v.statements.values[0])&&v.declarations.MatchesGlobalDecls(x.scopedSeqnDeclarations)
}
func ScopedSourceDefaultMethodInitAdmitted(x *Seqn)bool{
    v,known:=sourceDefaultMethodSeqnFields(x,scopedSourceDefaultMethodInit)
    if !known{return false}
    for i:=0;i<v.Len();i++{if !scopedSourceControlSeqnsChildAdmitted(v.At(i)){return false}}
    return true
}
func ScopedSourceDefaultMethodBodyAdmitted(x *Seqn)bool{
    v,known:=sourceDefaultMethodSeqnFields(x,scopedSourceDefaultMethodBody)
    if !known||v.Len()!=2{return false}
    init,ok:=v.At(0).(*Seqn)
    return ok&&ScopedSourceDefaultMethodInitAdmitted(init)&&scopedSourceDefaultMethodBodyCoreAdmitted(v.At(1))
}
func sourceNewDefaultMethodSeqn(v sourcewritervec.SourceWriterEffectVector[Stmt],site scopedSourceDefaultMethodSeqnSite,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    decls,known:=sourcewritervec.BuildFrom(v,[]Declaration(nil));if !known{return nil,false}
    x:=NewSeqn(v.Values(),nil,pos,info,trafo)
    x.sourceDefaultMethodSeqn=&scopedSourceDefaultMethodSeqn{x,site,v,decls}
    return x,true
}
// Actual cl.seqns source sequence result Vec; its declaration field
// is canonical Vector.empty, not Nil (distinct from call backassign).
func ScopedSourceNewDefaultMethodInitSeqn(v sourcewritervec.SourceWriterEffectVector[Stmt])(*Seqn,bool){
    if !v.Known(){return nil,false}
    for i:=0;i<v.Len();i++{if !scopedSourceControlSeqnsChildAdmitted(v.At(i)){return nil,false}}
    return sourceNewDefaultMethodSeqn(v,scopedSourceDefaultMethodInit,NoPosition,NoInfo,NoTrafos)
}
// Actual two source fields: retained init Seqn and retained core
// MethodBody CodeLevel block, source metadata of original input.
func ScopedSourceNewDefaultMethodBodySeqn(v sourcewritervec.SourceWriterEffectVector[Stmt],pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if !v.Known()||v.Len()!=2{return nil,false}
    init,ok:=v.At(0).(*Seqn)
    if !ok||!ScopedSourceDefaultMethodInitAdmitted(init)||!scopedSourceDefaultMethodBodyCoreAdmitted(v.At(1)){return nil,false}
    return sourceNewDefaultMethodSeqn(v,scopedSourceDefaultMethodBody,pos,info,trafo)
}

// Actual selected Nodes.Seqn collects LocalVarDecl from its explicit
// canonical empty Vector. The result is Vec0, so ++ retains the
// original statement Vector, widened to Node without another owner.
func scopedSourceDefaultMethodSubnodes(x *Seqn)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    if x==nil||x.sourceDefaultMethodSeqn==nil{return no,false}
    switch x.sourceDefaultMethodSeqn.site{
    case scopedSourceDefaultMethodInit:
        if !ScopedSourceDefaultMethodInitAdmitted(x){return no,false}
    case scopedSourceDefaultMethodBody:
        if !ScopedSourceDefaultMethodBodyAdmitted(x){return no,false}
    case scopedSourceDefaultMethodAssumeFalse:
        if !scopedSourceMethodAssumeFalseBodyAdmitted(x){return no,false}
    default:return no,false
    }
    return sourcewritervec.CovariantView[Stmt,Node](x.sourceDefaultMethodSeqn.statements)
}
// Actual MemberLevel.block root on the selected default method body.
// An unrelated Outline generated root is not a default method owner.
func scopedSourceDefaultMethodRootAdmitted(root *Seqn)bool{
    if !scopedSourceOutlineMemberBlockBound(root){return false}
    v:=root.sourceOutlineVectors
    if len(v.statements.values)!=1{return false}
    body,ok:=v.statements.values[0].(*Seqn)
    return ok&&ScopedSourceDefaultMethodBodyAdmitted(body)
}
