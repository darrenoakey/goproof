// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Decider.scala328–369/401–420/485–492 selected false debug,
// ordinary non-global assumptions and actual stock prover effects.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceAssumptionPair struct{term Term;debug sourceoption.Option[DebugExp]}
func sourceAssumptionPairKnown(p *sourceAssumptionPair)bool{return p!=nil&&sourcePathAssumptionTermKnown(p.term)&&p.debug.Known()&&p.debug.IsEmpty()}
type sourceAssumptionPairAuthority struct{self *sourceAssumptionPairAuthority;terms *sourceTermKeyEffects;ops *scalachamp.Ops[*sourceAssumptionPair]}
func sourceNewAssumptionPairAuthority(w *sourceTermKeyEffects)(*sourceAssumptionPairAuthority,bool){
 if !w.known(){return nil,false};o:=&sourceAssumptionPairAuthority{terms:w};o.self=o
 ops,k:=scalachamp.NewOps(func(p *sourceAssumptionPair)(uint32,bool){
  if !sourceAssumptionPairKnown(p){return 0,false};term,k:=sourceTermKeyHash(p.term,w);if !k{return 0,false};none,k:=scalavalue.ScalaCaseClassValueHash("None");if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("Tuple2",term,none)
 },func(a,b *sourceAssumptionPair)(bool,bool){if !sourceAssumptionPairKnown(a)||!sourceAssumptionPairKnown(b){return false,false};if a==b{return true,true};return sourceTermKeyEqual(a.term,b.term,w)},func(a,b *sourceAssumptionPair)(bool,bool){return a==b,sourceAssumptionPairKnown(a)&&sourceAssumptionPairKnown(b)})
 if !k{return nil,false};o.ops=ops;return o,true
}
type sourceDeciderAssumeWitness struct{
 self *sourceDeciderAssumeWitness
 decider *DefaultDeciderT
 pairs *sourceBuiltinOrderedWitness[*sourceAssumptionPair]
 pairAuthority *sourceAssumptionPairAuthority
 keyAuthority *sourceBuiltinKeyAuthority
 terms *sourceBuiltinOrderedWitness[Term]
 bools *sourceBooleanLiteralWitness
 path *sourcePathAssumeWitness
 recordClass,seqModule func()bool
 singletonPair func(*sourceAssumptionPair)bool
 log func(*DefaultDeciderT)(MemberSymbExLogger,bool)
 open func(MemberSymbExLogger,*DeciderAssumeRecord)(int32,bool)
 close func(MemberSymbExLogger,int32)bool
}
func(w *sourceDeciderAssumeWitness)known(d *DefaultDeciderT)bool{
 return w!=nil&&w.self==w&&w.decider==d&&sourceDefaultDeciderKnown(d)&&w.pairs.known()&&w.terms.known()&&w.pairAuthority!=nil&&w.pairAuthority.self==w.pairAuthority&&w.pairAuthority.terms.known()&&w.keyAuthority.known()&&w.keyAuthority.terms==w.pairAuthority.terms&&w.terms.keys==w.keyAuthority.axioms&&w.pairs.keys==w.pairAuthority.ops&&w.bools.known()&&w.path!=nil&&w.path.stack!=nil&&w.path.stack.layer.terms==w.terms&&w.path.configOwner!=nil&&w.recordClass!=nil&&w.seqModule!=nil&&w.singletonPair!=nil&&w.log!=nil&&w.open!=nil&&w.close!=nil
}
func sourceDeciderAssumeKnownTrue(d *DefaultDeciderT,t Term,w *sourceDeciderAssumeWitness)(bool,bool){
 if !w.known(d)||!sourcePathAssumptionTermKnown(t){return false,false}
 // Original stable True match before guarded pcs.assumptions.contains.
 truth,k:=sourceBooleanLiteralAccess(true,w.bools);if !k{return false,false};if truth==t{return true,true}
 p,k:=d.Pcs().(*LayeredPathConditionStack);if !k||!w.path.known(p){return false,false}
 a:=p.sourceStack.allAssumptions;if !a.known(){return false,false}
 // Original guarded pcs.assumptions.contains before quantifier
 // case (excluded), then actual retained And.ts.forall recursion.
 present,k:=a.elements.underlying.Contains(t);if !k||present{return present,k}
 if and,isAnd:=t.(*And);isAnd{
  for xs:=and.sourceAnd.members.terms;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){
   yes,k:=sourceDeciderAssumeKnownTrue(d,sourcewriterlist.Head(xs),w);if !k||!yes{return yes,k}
  }
  return true,true
 }
 return false,true
}
// Technical qualification of the identical original Decider owner
// across the two concrete BaseVerifier classes; no new source getter.
func sourceDeciderAssumeBase(d *DefaultDeciderT)(*sourceBaseVerifierOwner,bool){
 if !sourceDefaultDeciderKnown(d){return nil,false}
 switch v:=d.sourceDecider.witness.provider.self_.(type){
 case *WorkerVerifierImpl:
  if !sourceWorkerVerifierKnown(&v.WorkerVerifierBase)||v.sourceBase.decider!=d{return nil,false};return v.sourceBase,true
 case *DefaultMainVerifierImpl:
  if !sourceMainVerifierKnown(&v.DefaultMainVerifierBase)||v.sourceBase.decider!=d{return nil,false};return v.sourceBase,true
 }
 return nil,false
}
func sourceDeciderAssumeLog(d *DefaultDeciderT,w *sourceDeciderAssumeWitness)(MemberSymbExLogger,bool){
 l,k:=w.log(d);if !k||l==nil{return nil,false}
 b,k:=sourceDeciderAssumeBase(d);if !k||!b.symbEx.Known()||b.symbEx.IsEmpty(){return nil,false}
 return l,l==b.symbEx.Get()
}
func sourceDeciderAssumeWithoutSmoke(d *DefaultDeciderT,terms *sourceBuiltinOrderedSet[Term],infos *NoopAnalysisInfosT,w *sourceDeciderAssumeWitness)bool{
 if !w.known(d)||!terms.known()||infos==nil||infos.sourceNoop==nil||!sourceNoopAnalysisKnown(infos,infos.sourceNoop.witness){return false}
 // Original assumeWithoutSmokeChecks explicit false isDefinition and
 // fresh nodeIds/proverAssume closures; selected actual path false.
 b,k:=sourceDeciderAssumeBase(d);if !k||w.path.configOwner!=b.config{return false}
 p,k:=d.Pcs().(*LayeredPathConditionStack);if !k{return false}
 skip,k:=sourcePathStackMarkedInfeasible(p);if !k||skip{return false}
 return sourceDeciderAssumeAfterGate(d,terms,w)
}
func sourceDeciderAssumeAfterGate(d *DefaultDeciderT,terms *sourceBuiltinOrderedSet[Term],w *sourceDeciderAssumeWitness)bool{
 if !w.known(d)||!terms.known()||!w.recordClass(){return false}
 rec,k:=sourceNewDeciderAssumeRecord(terms);if !k{return false}
 log,k:=sourceDeciderAssumeLog(d,w);if !k{return false}
 id,k:=w.open(log,rec);if !k{return false}
 // Original terms.foreach independent pathConditions receiver each;
 // nodeIds(t) is canonical None, then independent prover foreach.
 if !terms.foreach(func(t Term)bool{
  pcs,k:=d.Pcs().(*LayeredPathConditionStack);return k&&sourcePathStackAddAssumption(pcs,t,sourceoption.None[int32](),w.path)
 }){return false}
 if !terms.foreach(func(t Term)bool{
  prover,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||prover!=d.sourceDecider.prover{return false};ops,k:=sourceZ3BoundOperations(prover);return k&&sourceZ3ProverAssume(prover,t,ops)
 }){return false}
 log,k=sourceDeciderAssumeLog(d,w);return k&&w.close(log,id)
}
func sourceDeciderAssumePairSet(d *DefaultDeciderT,set *sourceBuiltinOrderedSet[*sourceAssumptionPair],infos *NoopAnalysisInfosT,w *sourceDeciderAssumeWitness)bool{
 if !w.known(d)||!set.known()||!w.pairs.module(){return false}
 // Original filterNot(isKnownToBeTrue), newSpecificBuilder before
 // actual iterator and independent predicate per original pair.
 builder,k:=sourceBuiltinOrderedNewBuilder(w.pairs);if !k{return false}
 it,k:=set.iterator();if !k{return false}
 for{more,k:=it.hasNext();if !k{return false};if !more{break};pair,k:=it.next();if !k||!sourceAssumptionPairKnown(pair){return false};known,k:=sourceDeciderAssumeKnownTrue(d,pair.term,w);if !k||!known&&!builder.add(pair){return false}}
 filtered,k:=builder.result();if !k{return false}
 // Original debugMode getter even when filtered empty.
 if d.sourceDecider.witness.provider.self_.DebugMode(){return false}
 if filtered.elements.size==0{return true}
 // Original InsertionOrderedSet receiver before actual filtered.map
 // (independent constructor factory), selected IOS apply(IOS) identity.
 if !w.terms.module(){return false}
 terms,k:=sourceBuiltinOrderedMap(filtered,w.terms,func(p *sourceAssumptionPair)(Term,bool){if !sourceAssumptionPairKnown(p){return nil,false};return p.term,true});if !k{return false}
 return sourceDeciderAssumeWithoutSmoke(d,terms,infos,w)
}
func sourceDeciderAssumeExpNone(d *DefaultDeciderT,t Term,e,finalExp sourceoption.Option[silver.Exp],infos *NoopAnalysisInfosT,w *sourceDeciderAssumeWitness)bool{
 if !w.known(d)||!sourcePathAssumptionTermKnown(t)||!e.Known()||!finalExp.Known()||!finalExp.IsEmpty()||!e.IsEmpty()||!w.pairs.module(){return false}
 // Original IOS singleton apply(e), actual companion before fresh
 // (t,None), then its empty getter and independent incl.
 pair:=&sourceAssumptionPair{term:t,debug:sourceoption.None[DebugExp]()}
 token,k:=w.pairs.emptySet();if !k||token==nil{return false}
 empty,k:=sourceBuiltinOrderedRetainedEmpty(token,w.pairs,func(a any)bool{same,k:=w.pairs.same(a,token);return k&&same});if !k{return false}
 set,k:=empty.incl(pair);return k&&sourceDeciderAssumePairSet(d,set,infos,w)
}
func sourceDeciderAssumeDebugNone(d *DefaultDeciderT,t Term,debug sourceoption.Option[DebugExp],infos *NoopAnalysisInfosT,w *sourceDeciderAssumeWitness)bool{
 if !w.known(d)||!sourcePathAssumptionTermKnown(t)||!debug.Known()||!debug.IsEmpty()||!w.pairs.module()||!w.seqModule(){return false}
 pair:=&sourceAssumptionPair{term:t,debug:debug};if !w.singletonPair(pair){return false}
 seq:=sourcewriterlist.Literal(pair)
 set,k:=sourceBuiltinOrderedFromActualIterator(w.pairs,func()(func()(bool,bool),func()(*sourceAssumptionPair,bool),bool){it,k:=sourcewriterlist.NewSourceListIterator(seq);if !k{return nil,nil,false};return it.HasNext,it.Next,true})
 return k&&sourceDeciderAssumePairSet(d,set,infos,w)
}
