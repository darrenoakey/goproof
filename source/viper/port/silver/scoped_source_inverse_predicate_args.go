// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala59–60 actual predicate inverse arguments and map.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/deps/scalachamp"
)
func sourceInversePredicateActualArgs(p *sourceInversePredicatePrefix)(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 if p==nil||p.acc==nil{return no,false}
 loc,ok:=p.acc.Loc().(*PredicateAccess);if !ok||loc==nil||loc.Self()!=loc{return no,false}
 if sourcePredicateAccessListMarked(loc){args,known:=sourcePredicateAccessListArgs(loc);if !known{return no,false};return SourceDomainSeqList(args),true}
 args,known:=ScopedSourcePredicateAccessArgs(loc)
 if !known||!args.lowerMarked{return no,false}
 return SourceDomainSeqVector(args.lower),true
}
func sourceInversePredicateInvArgs(p *sourceInversePredicatePrefix)(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 if p==nil{return no,false}
 indexed,known:=sourceInverseZipWithIndex(p.invs);if !known{return no,false}
 return sourceLibrarySeqMap(indexed,func(v *sourceInverseIndexed[*DomainFunc])(Exp,bool){
    if v==nil||v.value==nil{return nil,false}
    // Actual independent pap.loc.args per mapped inverse.
    args,known:=sourceInversePredicateActualArgs(p);if !known{return nil,false}
    types:=ScopedSourceEmptyDomainMapN()
    app,known:=ScopedSourceDomainAppMapNApply(v.value,args,types,p.pos,p.info,p.errT);if !known{return nil,false}
    qvar,known:=sourceInverseSeqIndex(p.qvars,int(v.index));if !known||qvar==nil||qvar.Self()!=qvar{return nil,false}
    return NewEqCmp(app,qvar.LocalVar(),p.pos,p.info,p.errT),true
 })
}
type sourceInverseSubstitutionPair struct{key *LocalVar;value *DomainFuncApp}
func sourceInverseLocalVarPairs(keys SourceDomainSeq[*LocalVar],values SourceDomainSeq[*DomainFuncApp])(SourceDomainSeq[*sourceInverseSubstitutionPair],bool){
 var no SourceDomainSeq[*sourceInverseSubstitutionPair]
 if !keys.known()||!values.known()||keys.list.Known()!=values.list.Known(){return no,false}
 if keys.list.Known(){
    pairs:=sourcewriterlist.ZipWith(keys.list,values.list,func(a *LocalVar,b *DomainFuncApp)*sourceInverseSubstitutionPair{return &sourceInverseSubstitutionPair{a,b}})
    return SourceDomainSeqList(pairs),true
 }
 size:=keys.vector.Len();if values.vector.Len()<size{size=values.vector.Len()}
 selected:=make([]*sourceInverseSubstitutionPair,size)
 for i:=0;i<size;i++{selected[i]=&sourceInverseSubstitutionPair{keys.vector.At(i),values.vector.At(i)}}
 pairs,known:=sourcewritervec.BuildFrom(keys.vector,selected)
 return SourceDomainSeqVector(pairs),known
}
func sourceInverseLocalVarMap(p *sourceInversePredicatePrefix)(scalachamp.Map[*LocalVar,*DomainFuncApp],bool){
 if p==nil{return scalachamp.Map[*LocalVar,*DomainFuncApp]{},false}
 return sourceInverseLocalVarMapFrom(p.qvars,p.invsOfArgs)
}
func sourceInverseLocalVarMapFrom(qvars SourceDomainSeq[*LocalVarDecl],invsOfArgs SourceDomainSeq[*DomainFuncApp])(scalachamp.Map[*LocalVar,*DomainFuncApp],bool){
 var no scalachamp.Map[*LocalVar,*DomainFuncApp]
 // Original qvars.map completes before zip receiver and before toMap.
 keys,known:=sourceLibrarySeqMap(qvars,func(v *LocalVarDecl)(*LocalVar,bool){
    if v==nil||v.Self()!=v{return nil,false};return v.LocalVar(),true
 })
 if !known{return no,false}
 pairs,known:=sourceInverseLocalVarPairs(keys,invsOfArgs);if !known{return no,false}
 keyOps,known:=scalachamp.NewOps(
    func(v *LocalVar)(uint32,bool){return ScopedSourceFunctionChildHash(v)},
    func(a,b *LocalVar)(bool,bool){return sourcePermissionNodeProductEqual(a,b)},
    func(a,b *LocalVar)(bool,bool){if !sourcePermissionNodeProductAdmitted(a)||!sourcePermissionNodeProductAdmitted(b){return false,false};return a==b,true},
 )
 if !known{return no,false}
 ops,known:=scalachamp.NewMapOps(keyOps,func(a,b *DomainFuncApp)(bool,bool){if !scopedSourceDomainAppMapNKnown(a)||!scopedSourceDomainAppMapNKnown(b){return false,false};return a==b,true})
 if !known{return no,false}
 builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !known{return no,false}
 if !sourceLibrarySeqForall(pairs,func(pair *sourceInverseSubstitutionPair)bool{return pair!=nil&&builder.Add(pair.key,pair.value)}){return no,false}
 return builder.Result(),true
}
