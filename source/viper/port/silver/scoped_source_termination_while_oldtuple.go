// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala183–207 selected actual List tuple captures.
package silver
import("strconv";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceWhileConditionCopy struct{old Exp;assignment sourceoption.Option[*LocalVarAssign]}
type sourceWhileIndexedExp struct{exp Exp;index int32}
type sourceWhileExpCopy struct{old Exp;assign *LocalVarAssign}
type sourceWhileCopies struct{condition Exp;oldTuple SourceDomainSeq[Exp];assignments SourceDomainSeq[*LocalVarAssign];declarations SourceDomainSeq[Declaration]}
func sourceWhileCopyCondition(m *ProgramManagerBase,t *DecreasesTuple,n int32)(*sourceWhileConditionCopy,bool){
 f,k:=sourceDecreasesFields(t);if !k{return nil,false}
 if f.cond.IsEmpty(){
   return &sourceWhileConditionCopy{NewTrueLit(NoPosition,NoInfo,NoTrafos),sourceoption.None[*LocalVarAssign]()},true
 }
 cond:=f.cond.Get()
 name,k:=sourceProgramManagerUniqueName(m,"old_W"+strconv.FormatInt(int64(n),10)+"_C");if !k{return nil,false}
 v:=NewLocalVar(name,Bool,cond.Pos(),cond.Info(),cond.ErrT())
 assign:=NewLocalVarAssign(v,cond,cond.Pos(),cond.Info(),cond.ErrT())
 return &sourceWhileConditionCopy{v,sourceoption.Some(assign)},true
}
func sourceWhileCopyTuple(m *ProgramManagerBase,t *DecreasesTuple,n int32)(*sourceWhileCopies,bool){
 condition,k:=sourceWhileCopyCondition(m,t,n);if !k{return nil,false}
 f,k:=sourceDecreasesFields(t);if !k{return nil,false}
 if f.tuple.vector.Known(){return sourceWhileCopyTupleVector(m,f.tuple.vector,n,condition)}
 if !f.tuple.list.Known(){return nil,false}
 // Strict complete zipWithIndex (fresh pair per value) before
 // independent strict map. Original Int index increments with wrap.
 rest:=f.tuple.list;index:=int32(0)
 indexed,k:=sourcewriterlist.FromIteratorQualified(func()(*sourceWhileIndexedExp,bool,bool){
    if rest.IsEmpty(){return nil,false,true}
    e:=sourcewriterlist.Head(rest);rest=sourcewriterlist.DropOne(rest)
    p:=&sourceWhileIndexedExp{e,index};index++;return p,true,true
 });if !k{return nil,false}
 copied,k:=sourcewriterlist.MapQualified(indexed,func(p *sourceWhileIndexedExp)(*sourceWhileExpCopy,bool){
    if p==nil||!sourcePureFunctionNodeOwned(p.exp){return nil,false}
    e:=p.exp
    name,k:=sourceProgramManagerUniqueName(m,"old_W"+strconv.FormatInt(int64(n),10)+"_T"+strconv.FormatInt(int64(p.index),10));if !k{return nil,false}
    v:=NewLocalVar(name,e.Typ(),e.Pos(),e.Info(),e.ErrT())
    assign:=NewLocalVarAssign(v,e,v.Pos(),v.Info(),v.ErrT())
    return &sourceWhileExpCopy{v,assign},true
 });if !k{return nil,false}
 // Actual separate unzip with both fresh ordered builders (Nil
 // override retains canonical empty pair in source lower).
 pair:=sourcewriterlist.Unzip(copied,func(p *sourceWhileExpCopy)(Exp,*LocalVarAssign){return p.old,p.assign})
 oldTuple,assigns:=pair.First(),pair.Second()
 // Original tupleAssigns ++ conditionAssign: Option non-List
 // IterableOnce, strict concat builder consumes receiver then Option.
 remaining:=assigns;optionRead:=false
 assignments,k:=sourcewriterlist.FromIteratorQualified(func()(*LocalVarAssign,bool,bool){
    if !remaining.IsEmpty(){a:=sourcewriterlist.Head(remaining);remaining=sourcewriterlist.DropOne(remaining);return a,true,true}
    if !optionRead{optionRead=true;if condition.assignment.IsDefined(){return condition.assignment.Get(),true,true}}
    return nil,false,true
 });if !k{return nil,false}
 // Actual map to new declarations AFTER complete assignments.
 decls,k:=sourcewriterlist.MapQualified(assignments,func(a *LocalVarAssign)(Declaration,bool){
    if !sourcePureFunctionNodeOwned(a){return nil,false}
    lhs,k:=a.Lhs().(*LocalVar);if !k{return nil,false}
    name:=lhs.Name()
    typ:=a.Rhs().Typ()
    return NewLocalVarDecl(name,typ,NoPosition,NoInfo,NoTrafos),true
 });if !k{return nil,false}
 return &sourceWhileCopies{condition.old,SourceDomainSeqList(oldTuple),SourceDomainSeqList(assignments),SourceDomainSeqList(decls)},true
}
