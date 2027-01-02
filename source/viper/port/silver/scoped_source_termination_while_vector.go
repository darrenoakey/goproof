// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala190–207 selected actual Vector tuples.
package silver
import("strconv";"gobra-direct/viper/deps/sourcewritervec")
func sourceWhileCopyTupleVector(m *ProgramManagerBase,tuple sourcewritervec.SourceWriterEffectVector[Exp],n int32,condition *sourceWhileConditionCopy)(*sourceWhileCopies,bool){
 if !tuple.Known()||condition==nil||!condition.assignment.Known(){return nil,false}
 // Original complete zipWithIndex new strict Vector tuple result.
 var index int32
 indexed,k:=sourcewritervec.Map(tuple,func(e Exp)(*sourceWhileIndexedExp,bool){p:=&sourceWhileIndexedExp{e,index};index++;return p,true});if !k{return nil,false}
 copied,k:=sourcewritervec.Map(indexed,func(p *sourceWhileIndexedExp)(*sourceWhileExpCopy,bool){
    if p==nil||!sourcePureFunctionNodeOwned(p.exp){return nil,false}
    e:=p.exp
    name,k:=sourceProgramManagerUniqueName(m,"old_W"+strconv.FormatInt(int64(n),10)+"_T"+strconv.FormatInt(int64(p.index),10));if !k{return nil,false}
    v:=NewLocalVar(name,e.Typ(),e.Pos(),e.Info(),e.ErrT())
    assign:=NewLocalVarAssign(v,e,v.Pos(),v.Info(),v.ErrT())
    return &sourceWhileExpCopy{v,assign},true
 });if !k{return nil,false}
 // Original separate unzip strict builders, both consume one tuple
 // per iteration in order, then respective result and fresh tuple.
 var old []Exp
 var assigns []*LocalVarAssign
 for i:=0;i<copied.Len();i++{p:=copied.At(i);old=append(old,p.old);assigns=append(assigns,p.assign)}
 oldTuple,k:=sourcewritervec.BuildFrom(copied,old);if !k{return nil,false}
 tupleAssigns,k:=sourcewritervec.BuildFrom(copied,assigns);if !k{return nil,false}
 pair:=&struct{old sourcewritervec.SourceWriterEffectVector[Exp];assigns sourcewritervec.SourceWriterEffectVector[*LocalVarAssign]}{oldTuple,tupleAssigns}
 // Original Vector.appendedAll(Option) knownSize=0/1; None retains
 // the actual receiver, Some selected tinyAppend original one append.
 assignments:=pair.assigns
 if condition.assignment.IsDefined(){assignments,k=sourcewritervec.AppendOne(assignments,condition.assignment.Get());if !k{return nil,false}}
 decls,k:=sourcewritervec.Map(assignments,func(a *LocalVarAssign)(Declaration,bool){
    if !sourcePureFunctionNodeOwned(a){return nil,false}
    lhs,k:=a.Lhs().(*LocalVar);if !k{return nil,false}
    name:=lhs.Name();typ:=a.Rhs().Typ()
    return NewLocalVarDecl(name,typ,NoPosition,NoInfo,NoTrafos),true
 });if !k{return nil,false}
 return &sourceWhileCopies{condition.old,SourceDomainSeqVector(pair.old),SourceDomainSeqVector(assignments),SourceDomainSeqVector(decls)},true
}
