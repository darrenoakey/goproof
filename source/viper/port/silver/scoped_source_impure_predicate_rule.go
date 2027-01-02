// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ImpureAssumeRewriter.scala67–91 actual selected PredicateAccessPredicate
// rule, retained LazyList dummy args and original parent guard.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
func sourceAssumeFrameArgsLength(c *sourceAssumeFrameCondition)(int,bool){
 if c==nil{return 0,false}
 if c.lazyArgs!=nil{
    if c.args.known(){return 0,false}
    return sourceDummyLength(c.lazyArgs)
 }
 return sourceInverseSeqLength(c.args)
}
func sourceAssumeFrameReplacementMap(c *sourceAssumeFrameCondition,rcv SourceDomainSeq[Exp])(scalachamp.Map[Exp,Exp],bool){
 var no scalachamp.Map[Exp,Exp]
 if c==nil{return no,false}
 if c.lazyArgs!=nil{
    if c.args.known(){return no,false}
    return sourceAssumeLazyReplacementMap(c.lazyArgs,rcv)
 }
 pairs,known:=sourceAssumeZipArgs(c.args,rcv);if !known{return no,false}
 return sourceAssumeReplacementMap(pairs)
}
func sourceAssumePredicateLoc(pap *PredicateAccessPredicate)(*PredicateAccess,bool){
 x,ok:=pap.Loc().(*PredicateAccess)
 return x,ok&&x!=nil&&x.Self()==x
}
func sourceAssumePredicateDeclaration(pap *PredicateAccessPredicate,p *Program)(*Predicate,bool){
 loc,known:=sourceAssumePredicateLoc(pap);if !known{return nil,false}
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{return nil,false}
 pred,ok:=loc.Loc(p).(*Predicate)
 return pred,ok&&sourceAssumeResourceKnown(pred)
}
func sourceAssumePredicateArgs(pap *PredicateAccessPredicate)(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 loc,known:=sourceAssumePredicateLoc(pap);if !known{return no,false}
 if sourcePredicateAccessListMarked(loc){args,known:=sourcePredicateAccessListArgs(loc);return SourceDomainSeqList(args),known}
 args,known:=ScopedSourcePredicateAccessArgs(loc)
 if !known||!args.lowerMarked{return no,false}
 return SourceDomainSeqVector(args.lower),true
}
func sourceAssumeZipStrictLazy(args SourceDomainSeq[Exp],dummy *sourceDummyTaken)(SourceDomainSeq[*sourceAssumeReplacePair],bool){
 var no SourceDomainSeq[*sourceAssumeReplacePair]
 if !args.known()||dummy==nil{return no,false}
 lazy:=&sourceDummyIterator{current:dummy}
 pair:=func(a,b Exp)*sourceAssumeReplacePair{return &sourceAssumeReplacePair{a,b}}
 if args.list.Known(){
    out,known:=sourcewriterlist.ZipWithIterator(args.list,lazy.hasNext,lazy.next,pair)
    return SourceDomainSeqList(out),known
 }
 var out []*sourceAssumeReplacePair
 for i:=0;i<args.vector.Len();i++{
    yes,known:=lazy.hasNext();if !known{return no,false};if !yes{break}
    a:=args.vector.At(i)
    b,known:=lazy.next();if !known{return no,false}
    out=append(out,pair(a,b))
 }
 result,known:=sourcewritervec.BuildFrom(args.vector,out)
 return SourceDomainSeqVector(result),known
}
func sourceAssumeConstSeqEmpty(v SourceDomainSeq[Exp])(bool,bool){
 if !v.known(){return false,false}
 if v.list.Known(){return v.list.IsEmpty(),true}
 return v.vector.Len()==0,true
}
func(o *ImpureAssumeRewriterT)sourceAssumePredicateRule(pap *PredicateAccessPredicate,p *Program,c Exp,ancestors sourcewriterlist.List[Node],parent func()(sourceoption.Option[Node],bool),context *sourceAssumeResourceContext,state *sourceImpureAssumeState,simplify func(Exp)(Exp,bool))(Exp,bool){
 if _,known:=ScopedSourceAccessPermissionOption(pap);!known{return nil,false}
 inside,known:=sourceAssumeInsideWand(ancestors);if !known{return nil,false}
 // Original lazy from(0).map closure, no actual predicate lookup
 // until each dummy value is first demanded by zip.
 mapped:=sourceNewDummyMapped(func(index int32)(Exp,bool){
    pred,known:=sourceAssumePredicateDeclaration(pap,p);if !known{return nil,false}
    formals,known:=sourceInversePredicateArgs(pred);if !known{return nil,false}
    formal,known:=sourceInverseSeqIndex(formals,int(index));if !known||formal==nil||formal.Self()!=formal{return nil,false}
    typ:=formal.Typ()
    return NewLocalVar(fmt.Sprintf("__iar__dummy%d",index),typ,NoPosition,NoInfo,NoTrafos),true
 })
 args,known:=sourceAssumePredicateArgs(pap);if !known{return nil,false}
 n,known:=sourceInverseSeqLength(args);if !known{return nil,false}
 dummy:=sourceDummyTake(mapped,int32(n))
 // Original independent pred.loc.args read before actual shorter zip
 // with the same unforced dummy receiver, then separate complete map.
 args,known=sourceAssumePredicateArgs(pap);if !known{return nil,false}
 pairs,known:=sourceAssumeZipStrictLazy(args,dummy);if !known{return nil,false}
 eqs,known:=sourceLibrarySeqMap(pairs,func(pair *sourceAssumeReplacePair)(Exp,bool){
    return NewEqCmp(pair.key,pair.value,NoPosition,NoInfo,NoTrafos),true
 })
 if !known{return nil,false}
 isEmpty,known:=sourceAssumeConstSeqEmpty(eqs);if !known{return nil,false}
 var condition Exp
 if isEmpty{condition=NewTrueLit(NoPosition,NoInfo,NoTrafos)}else{
    condition,known=sourceInverseArgsConjunction(eqs,NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 }
 cond:=NewAnd(c,condition,NoPosition,NoInfo,NoTrafos)
 frame:=&sourceAssumeFrame{&sourceAssumeFrameCondition{condition:cond,lazyArgs:dummy},pap.Perm()}
 pred,known:=sourceAssumePredicateDeclaration(pap,p);if !known{return nil,false}
 old,known:=context.getOrElse(pred);if !known{return nil,false}
 pred,known=sourceAssumePredicateDeclaration(pap,p);if !known{return nil,false}
 frames:=sourcewriterlist.AppendOne(old,frame)
 if !context.addOne(pred,frames){return nil,false}
 if inside{return pap,true}
 // Original && parentOption.fold(true)(!isInstanceOf[Unfolding])
 // is lazy and only demanded outside the wand case.
 if parent==nil{return nil,false}
 par,known:=parent();if !known||!par.Known(){return nil,false}
 if par.IsDefined(){if _,insideUnfolding:=par.Get().(*Unfolding);insideUnfolding{return pap,true}}
 loc,known:=sourceAssumePredicateLoc(pap);if !known{return nil,false}
 cp:=NewCurrentPerm(loc,pap.Pos(),pap.Info(),pap.ErrT())
 args,known=sourceAssumePredicateArgs(pap);if !known{return nil,false}
 return o.sourceGeneratePermUsingFunc(state,old,args,pap.Perm(),cp,sourceoption.None[Exp](),simplify)
}
