// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala51–58 actual predicate inverse prefix.
package silver
import "fmt"
type sourceInverseIndexed[A any]struct{value A;index int32}
func sourceInverseZipWithIndex[A any](s SourceDomainSeq[A])(SourceDomainSeq[*sourceInverseIndexed[A]],bool){
 var index int32
 return sourceLibrarySeqMap(s,func(v A)(*sourceInverseIndexed[A],bool){
    out:=&sourceInverseIndexed[A]{v,index}
    index++
    return out,true
 })
}
type sourceInversePredicatePrefix struct{
 forall *Forall
 cond Exp
 acc *PredicateAccessPredicate
 domain string
 info Info
 pos Position
 errT ErrorTrafo
 qvars SourceDomainSeq[*LocalVarDecl]
 pred *Predicate
 args SourceDomainSeq[*LocalVarDecl]
 invs SourceDomainSeq[*DomainFunc]
 invsOfArgs SourceDomainSeq[*DomainFuncApp]
}
func sourceInversePredicateArgs(pred *Predicate)(SourceDomainSeq[*LocalVarDecl],bool){
 var no SourceDomainSeq[*LocalVarDecl]
 if sourceParsedPredicateMarked(pred){o,k:=sourceParsedPredicateFields(pred);if !k{return no,false};return SourceDomainSeqList(o.args),true}
 o,k:=ScopedSourcePredicateFieldsOf(pred);if !k{return no,false}
 return SourceDomainSeqVector(o.Args),true
}
func(i *InverseFunctionsT)sourceInversePredicatePrefix(m *scopedSourceQuantifiedPermissionMatch,p *Program)(*sourceInversePredicatePrefix,bool){
 if i==nil||m==nil||m.forall==nil{return nil,false}
 domain:=fmt.Sprintf("Inverse_%d",int32(i.counter))
 info:=m.forall.Info();pos:=m.forall.Pos();errT:=m.forall.ErrT()
 pap,ok:=m.access.(*PredicateAccessPredicate);if !ok||pap==nil||pap.Self()!=pap{return nil,false}
 qvars,known:=sourceInverseVariables(m.forall);if !known{return nil,false}
 loc,ok:=pap.Loc().(*PredicateAccess);if !ok||loc==nil||loc.Self()!=loc{return nil,false}
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{return nil,false}
 pred,ok:=loc.Loc(p).(*Predicate);if !ok||pred==nil{return nil,false}
 formalArgs,known:=sourceInversePredicateArgs(pred);if !known{return nil,false}
 indexed,known:=sourceInverseZipWithIndex(qvars);if !known{return nil,false}
 invs,known:=sourceLibrarySeqMap(indexed,func(v *sourceInverseIndexed[*LocalVarDecl])(*DomainFunc,bool){
    if v==nil||v.value==nil||v.value.Self()!=v.value{return nil,false}
    name:=fmt.Sprintf("inv_%d_%d",int32(i.counter),v.index)
    typ:=v.value.Typ()
    if formalArgs.list.Known(){return NewScopedSourceDomainFuncList(name,formalArgs.list,typ,false,pos,info,domain,errT)}
    return NewScopedSourceDomainFuncVector(name,formalArgs.vector,typ,pos,info,domain,errT)
 })
 if !known{return nil,false}
 i.counter=int(int32(i.counter)+1)
 invsOfArgs,known:=sourceLibrarySeqMap(invs,func(inv *DomainFunc)(*DomainFuncApp,bool){
    args,known:=sourceLibrarySeqMap(formalArgs,func(v *LocalVarDecl)(Exp,bool){
        if v==nil||v.Self()!=v{return nil,false}
        return v.LocalVar(),true
    })
    if !known{return nil,false}
    types:=ScopedSourceEmptyDomainMapN()
    return ScopedSourceDomainAppMapNApply(inv,args,types,pos,info,errT)
 })
 if !known{return nil,false}
 return &sourceInversePredicatePrefix{m.forall,m.condition,pap,domain,info,pos,errT,qvars,pred,formalArgs,invs,invsOfArgs},true
}
