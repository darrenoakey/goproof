// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Selected Gobra CallEncoding.scala78–83,125–135, Silver Statement.scala154:
// Seqn(backAssignments,Seq()) retains the original Vector of assignments
// and the canonical immutable Nil, not a declaration Vector.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/sourcewritervec"
)

type scopedSourceMethodBackAssignments struct{
    owner *Seqn
    statements sourcewritervec.SourceWriterEffectVector[Stmt]
}
// Actual source viperTarget non-LocalVar arm calls valueAssign on
// FieldAccess. A LocalVar target returns None, never an assignment.
// The selected branch cannot produce an extension declaration.
func scopedSourceMethodBackAssignmentBound(s Stmt)bool{
    x,ok:=s.(*FieldAssign)
    return ok&&x!=nil&&x.Self()==x
}
func ScopedSourceNewMethodBackAssignments(assignments sourcewritervec.SourceWriterEffectVector[AbstractAssign],pos Position,info Info,errT ErrorTrafo)(*Seqn,bool){
    statements,known:=sourcewritervec.CovariantView[AbstractAssign,Stmt](assignments)
    if !known{return nil,false}
    for i:=0;i<statements.Len();i++{if !scopedSourceMethodBackAssignmentBound(statements.At(i)){return nil,false}}
    seqn:=NewSeqn(statements.Values(),nil,pos,info,errT)
    seqn.sourceMethodBackAssignments=&scopedSourceMethodBackAssignments{seqn,statements}
    return seqn,true
}
func ScopedSourceMethodBackAssignmentsMarked(seqn *Seqn)bool{return seqn!=nil&&seqn.sourceMethodBackAssignments!=nil}
// The source site's Nil declaration occurrence is proved by the actual
// constructor, not nil slice equality. This view does not qualify any
// derived scopedDecls cache or other Seqn source site.
func ScopedSourceMethodBackAssignments(seqn *Seqn)(sourcewritervec.SourceWriterEffectVector[Stmt],bool){
    var no sourcewritervec.SourceWriterEffectVector[Stmt]
    if seqn==nil||seqn.Self()!=seqn||seqn.sourceOutlineVectors!=nil||seqn.sourceParsedSeqn!=nil||seqn.sourceOutlineGeneratedLower!=nil||seqn.sourceDefaultMethodSeqn!=nil||seqn.sourceMethodBackAssignments==nil||seqn.scopedSeqnDeclarations!=nil{return no,false}
    v:=seqn.sourceMethodBackAssignments
    if v.owner!=seqn||!v.statements.Known()||v.statements.Len()!=len(seqn.ss){return no,false}
    for i,s:=range seqn.ss{
        original:=v.statements.At(i)
        if !scopedSourceMethodBackAssignmentBound(original)||original!=s{return no,false}
    }
    return v.statements,true
}

// Actual lazy first-list Seqn product. The second child is the
// canonical Nil declaration site and has no map callbacks.
func ScopedSourceMethodBackAssignmentChildren(x *Seqn)(sourcewritervec.SourceWriterEffectVector[Stmt],bool){
    v,known:=ScopedSourceMethodBackAssignments(x);if !known{return v,false}
    children:=x.Children()
    if len(children)!=2{return v,false}
    ss,ok:=children[0].([]Stmt)
    if !ok||len(ss)!=len(x.ss)||reflect.ValueOf(ss).Pointer()!=reflect.ValueOf(x.ss).Pointer(){return v,false}
    decls,ok:=children[1].([]Declaration)
    return v,ok&&decls==nil
}
// Actual withChildren comparison re-demands the lazy product. The
// original retained Vec is compared before the second Nil slot.
func ScopedSourceMethodBackAssignmentChildrenEqual(x *Seqn,mapped sourcewritervec.SourceWriterEffectVector[Stmt],equal func(Stmt,Stmt)(bool,bool))(bool,bool){
    v,known:=ScopedSourceMethodBackAssignments(x);if !known||equal==nil{return false,false}
    children:=x.Children()
    if len(children)!=2{return false,false}
    ss,ok:=children[0].([]Stmt)
    if !ok||len(ss)!=len(x.ss)||reflect.ValueOf(ss).Pointer()!=reflect.ValueOf(x.ss).Pointer(){return false,false}
    same,known:=scopedSourceMethodCallVectorEqual(v,mapped,equal)
    if !known||!same{return same,known}
    decls,ok:=children[1].([]Declaration)
    if !ok||decls!=nil{return false,false}
    return true,true
}
func ScopedSourceRebuildMethodBackAssignments(x *Seqn,mapped sourcewritervec.SourceWriterEffectVector[Stmt])(*Seqn,bool){
    original,known:=ScopedSourceMethodBackAssignments(x)
    if !known||!sourcewritervec.SameCanonical(original,mapped){return nil,false}
    for i:=0;i<mapped.Len();i++{if !scopedSourceMethodBackAssignmentBound(mapped.At(i)){return nil,false}}
    constructor:=RewritableObj.primaryConstructors(x)
    first:=[]any{mapped.Values(),[]Declaration(nil)}
    second:=x.GetMetadata()
    if len(second)!=3{return nil,false}
    pos,pok:=second[0].(Position);info,iok:=second[1].(Info);trafo,tok:=second[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,v:=range []any{pos,info,trafo}{rv:=reflect.ValueOf(v);if rv.Kind()==reflect.Pointer&&rv.IsNil(){return nil,false}}
    result,ok:=constructor(append(first,second...)).(*Seqn)
    if !ok||result==nil||result.Self()!=result{return nil,false}
    result.sourceMethodBackAssignments=&scopedSourceMethodBackAssignments{result,mapped}
    _,known=ScopedSourceMethodBackAssignments(result)
    return result,known
}
