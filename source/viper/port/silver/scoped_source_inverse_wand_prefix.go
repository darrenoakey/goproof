// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala74–82 actual MagicWand inverse prefix.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
type sourceInverseWandPrefix struct{
 forall *Forall
 cond Exp
 wand *MagicWand
 domain string
 info Info
 pos Position
 errT ErrorTrafo
 qvars SourceDomainSeq[*LocalVarDecl]
 bodyVars sourcewritervec.SourceWriterEffectVector[Exp]
 args sourcewriterlist.List[*LocalVarDecl]
 invs SourceDomainSeq[*DomainFunc]
 invsOfArgs SourceDomainSeq[*DomainFuncApp]
}
func(i *InverseFunctionsT)sourceInverseWandPrefix(m *scopedSourceQuantifiedPermissionMatch,p *Program)(*sourceInverseWandPrefix,bool){
 if i==nil||m==nil||m.forall==nil{return nil,false}
 domain:=fmt.Sprintf("Inverse_%d",int32(i.counter))
 info:=m.forall.Info();pos:=m.forall.Pos();errT:=m.forall.ErrT()
 wand,ok:=m.access.(*MagicWand);if !ok||wand==nil||wand.Self()!=wand{return nil,false}
 qvars,known:=sourceInverseVariables(m.forall);if !known{return nil,false}
 bodyVars,known:=sourceWandEvaluateVariables(wand,p);if !known{return nil,false}
 // Original bodyVars.indices.toList complete before actual formal map.
 n:=bodyVars.Len()
 indices:=make([]int32,n)
 for i:=range indices{indices[i]=int32(i)}
 indexList:=sourcewriterlist.Literal(indices...)
 formalArgs,known:=sourcewriterlist.MapQualified(indexList,func(index int32)(*LocalVarDecl,bool){
    name:=fmt.Sprintf("x%d",index)
    v:=bodyVars.At(int(index))
    if !sourcePureFunctionNodeOwned(v){return nil,false}
    return NewLocalVarDecl(name,v.Typ(),pos,info,errT),true
 })
 if !known{return nil,false}
 indexed,known:=sourceInverseZipWithIndex(qvars);if !known{return nil,false}
 invs,known:=sourceLibrarySeqMap(indexed,func(v *sourceInverseIndexed[*LocalVarDecl])(*DomainFunc,bool){
    if v==nil||v.value==nil||v.value.Self()!=v.value{return nil,false}
    name:=fmt.Sprintf("inv_%d_%d",int32(i.counter),v.index)
    return NewScopedSourceDomainFuncList(name,formalArgs,v.value.Typ(),false,pos,info,domain,errT)
 })
 if !known{return nil,false}
 i.counter=int(int32(i.counter)+1)
 invsOfArgs,known:=sourceLibrarySeqMap(invs,func(inv *DomainFunc)(*DomainFuncApp,bool){
    args,known:=sourcewriterlist.MapQualified(formalArgs,func(v *LocalVarDecl)(Exp,bool){
        if v==nil||v.Self()!=v{return nil,false};return v.LocalVar(),true
    })
    if !known{return nil,false}
    types:=ScopedSourceEmptyDomainMapN()
    return ScopedSourceDomainAppMapNApply(inv,SourceDomainSeqList(args),types,pos,info,errT)
 })
 if !known{return nil,false}
 return &sourceInverseWandPrefix{m.forall,m.condition,wand,domain,info,pos,errT,qvars,bodyVars,formalArgs,invs,invsOfArgs},true
}
