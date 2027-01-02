// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala82–85 actual MagicWand inverse args/maps.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
)
func sourceInverseWandInvArgs(p *sourceInverseWandPrefix)(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 if p==nil{return no,false}
 indexed,known:=sourceInverseZipWithIndex(p.invs);if !known{return no,false}
 return sourceLibrarySeqMap(indexed,func(v *sourceInverseIndexed[*DomainFunc])(Exp,bool){
    if v==nil||v.value==nil{return nil,false}
    // Original retained same bodyVars Vector, no remap.
    args:=SourceDomainSeqVector(p.bodyVars)
    types:=ScopedSourceEmptyDomainMapN()
    app,known:=ScopedSourceDomainAppMapNApply(v.value,args,types,p.pos,p.info,p.errT);if !known{return nil,false}
    qvar,known:=sourceInverseSeqIndex(p.qvars,int(v.index));if !known||qvar==nil||qvar.Self()!=qvar{return nil,false}
    // Original wand arm EqCmp(... )() default metadata, unlike PAP.
    return NewEqCmp(app,qvar.LocalVar(),NoPosition,NoInfo,NoTrafos),true
 })
}
func sourceInverseWandInvArgs1(p *sourceInverseWandPrefix,m scalachamp.Map[*LocalVar,*DomainFuncApp])(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 if p==nil{return no,false}
 indexed,known:=sourceInverseZipWithIndex(SourceDomainSeqVector(p.bodyVars));if !known{return no,false}
 return sourceLibrarySeqMap(indexed,func(v *sourceInverseIndexed[Exp])(Exp,bool){
    if v==nil{return nil,false}
    actual,known:=sourceInverseReplaceLocalMap(v.value,m);if !known{return nil,false}
    formal,known:=sourceInverseSeqIndex(SourceDomainSeqList(p.args),int(v.index));if !known||formal==nil||formal.Self()!=formal{return nil,false}
    return NewEqCmp(actual,formal.LocalVar(),p.pos,p.info,p.errT),true
 })
}
func sourceInverseWandConjunction(p *sourceInverseWandPrefix)(SourceDomainSeq[Exp],Exp,bool){
 var no SourceDomainSeq[Exp]
 invArgs,known:=sourceInverseWandInvArgs(p);if !known{return no,nil,false}
 m,known:=sourceInverseLocalVarMapFrom(p.qvars,p.invsOfArgs);if !known{return no,nil,false}
 args1,known:=sourceInverseWandInvArgs1(p,m);if !known{return no,nil,false}
 conjunction,known:=sourceInverseArgsConjunction(args1,p.pos,p.info,p.errT)
 return invArgs,conjunction,known
}
