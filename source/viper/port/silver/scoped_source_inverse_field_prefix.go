// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala19–34 actual matched FieldAccessPredicate prefix.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceInverseFieldPrefix struct{
 forall *Forall
 cond Exp
 acc *FieldAccessPredicate
 domain string
 info Info
 pos Position
 errT ErrorTrafo
 qvars SourceDomainSeq[*LocalVarDecl]
 r *LocalVarDecl
 invs SourceDomainSeq[*DomainFunc]
 invsOfR SourceDomainSeq[*DomainFuncApp]
}
func sourceInverseVariables(f *Forall)(SourceDomainSeq[*LocalVarDecl],bool){
 var no SourceDomainSeq[*LocalVarDecl]
 if ScopedSourceLibraryQuantifierMarked(f){o,k:=sourceLibraryQuantifierFields(f);if !k{return no,false};return o.vars,true}
 o,k:=sourceQuantifiedProductFields(f);if !k{return no,false}
 return SourceDomainSeqVector(o.variables.lower),true
}
func(i *InverseFunctionsT)sourceInverseFieldPrefix(m *scopedSourceQuantifiedPermissionMatch)(*sourceInverseFieldPrefix,bool){
 if i==nil||m==nil||m.forall==nil{return nil,false}
 domName:=fmt.Sprintf("Inverse_%d",int32(i.counter))
 info:=m.forall.Info();pos:=m.forall.Pos();errT:=m.forall.ErrT()
 fap,ok:=m.access.(*FieldAccessPredicate);if !ok||fap==nil||fap.Self()!=fap{return nil,false}
 qvars,known:=sourceInverseVariables(m.forall);if !known{return nil,false}
 r:=NewLocalVarDecl("r",Ref,NoPosition,NoInfo,NoTrafos)
 invs,known:=sourceLibrarySeqMap(qvars,func(qvar *LocalVarDecl)(*DomainFunc,bool){
    if qvar==nil||qvar.Self()!=qvar{return nil,false}
    name:=fmt.Sprintf("inv_%d",int32(i.counter))
    args:=sourcewriterlist.Cons(r,sourcewriterlist.Nil[*LocalVarDecl]())
    typ:=qvar.Typ()
    inv,known:=NewScopedSourceDomainFuncList(name,args,typ,false,pos,info,domName,errT)
    if !known{return nil,false}
    i.counter=int(int32(i.counter)+1)
    return inv,true
 })
 if !known{return nil,false}
 invsOfR,known:=sourceLibrarySeqMap(invs,func(inv *DomainFunc)(*DomainFuncApp,bool){
    arg:=r.LocalVar()
    args:=sourcewriterlist.Cons[Exp](arg,sourcewriterlist.Nil[Exp]())
    types:=ScopedSourceEmptyDomainMapN()
    return ScopedSourceDomainAppMapNApply(inv,SourceDomainSeqList(args),types,pos,info,errT)
 })
 if !known{return nil,false}
 return &sourceInverseFieldPrefix{m.forall,m.condition,fap,domName,info,pos,errT,qvars,r,invs,invsOfR},true
}
