// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Bind actual retained selected MainVerifier component graph to
// original preamble consumers without substituting native receivers.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
func sourceMainBindActualPreamble(m *DefaultMainVerifierImpl,w *sourceMainCompletePreambleEffects,snap *sourcePredicateSnapEffects)bool{
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||w==nil||w.self!=w||w.verifier!=m||w.z3Binding!=nil{return false}
 o:=m.sourceMain
 if o.preamble!=nil||!o.aggregate.known(m)||!snap.known(o.snap)||w.prefix==nil||w.prefix.config!=o.config||!w.prefix.known(m)||w.analysis==nil||w.analysis.orders!=o.orders||!w.analysis.known(m)||w.analysis.userBinding==nil||w.analysis.userBinding.actual!=o.domains||w.analysis.builtinBinding==nil||w.analysis.concreteBinding==nil||w.analysis.functionsBinding==nil{return false}
 a:=w.analysis;wrap:=a.wrappers;static:=wrap.preamble;comments:=static.comments
 if w.prefix.comments!=comments||!static.known(m){return false}
 // These are actual original independent nested object/val getters.
 // Preserve actual source receiver demand and never reuse a previous
 // prover/pool across distinct original occurrences.
 w.prefix.allProvers=func(v DefaultMainVerifier)(AllProvers,bool){if v!=m{return nil,false};p,k:=m.AllProvers().(*DefaultAllProversT);return p,k&&p!=nil&&sourceAggregateBaseKnown(p.sourceAggregate,&p.ProverLikeBase)}
 comments.decider=func(v DefaultMainVerifier)(Decider,bool){if v!=m{return nil,false};d:=m.Decider();actual,k:=d.(*DefaultDeciderT);return actual,k&&actual==m.sourceBase.decider&&sourceDefaultDeciderKnown(actual)}
 comments.prover=func(d Decider)(Prover,bool){actual,k:=d.(*DefaultDeciderT);if !k||actual!=m.sourceBase.decider||!sourceDefaultDeciderKnown(actual){return nil,false};p,k:=actual.Prover().(*Z3ProverStdIOImpl);return p,k&&sourceZ3ProverKnown(p)}
 comments.poolManager=func(v DefaultMainVerifier)(VerificationPoolManager,bool){if v!=m{return nil,false};p,k:=m.VerificationPoolManager_().(*DefaultVerificationPoolManager);return p,k&&sourceVerificationPoolKnown(p)&&p.sourcePool.main==m}
 comments.pooled=func(p VerificationPoolManager)(DefaultPooledVerifiers,bool){q,k:=p.(*DefaultVerificationPoolManager);if !k||!sourceVerificationPoolKnown(q)||q.sourcePool.main!=m{return nil,false};v,k:=q.PooledVerifiers().(*_pooledVerifiersT);return v,k&&v!=nil&&sourceAggregateBaseKnown(v.sourceAggregate,&v.ProverLikeBase)}
 w.prefix.reporter=func(v DefaultMainVerifier)(silver.Reporter,bool){if v!=m{return nil,false};return m.Reporter(),true}
 w.prefix.uniqueId=func(v DefaultMainVerifier)(string,bool){if v!=m{return "",false};return m.UniqueId(),true}
 w.prefix.predSnapGenerator=func(v DefaultMainVerifier)(*PredicateSnapGenerator,bool){if v!=m{return nil,false};x:=m.PredSnapGenerator();_,k:=sourcePredicateSnapFields(x);return x,k&&x==o.snap}
 w.prefix.setupPredSnap=func(x *PredicateSnapGenerator,p *silver.Program)bool{return x==o.snap&&sourcePredicateSnapSetup(x,p,snap)}
 static.reader=func(v DefaultMainVerifier)(*SMTLib2PreambleReader,bool){if v!=m{return nil,false};r,k:=m.PreambleReader().(*SMTLib2PreambleReader);return r,k&&r==o.reader&&r.sourcePreamble.known(r)}
 static.reporter=w.prefix.reporter
 static.logger=func(v DefaultMainVerifier)(Logger,bool){if v!=m{return nil,false};return m.Logger(),true}
 a.predicateSupporter=func(v DefaultMainVerifier)(PredicateVerificationUnit,bool){if v!=m{return nil,false};p,k:=m.PredicateSupporter().(*PredicateSupporterObjT);return p,k&&p==o.predicate&&sourcePredicateSupporterKnown(p)}
 a.functionsSupporter=func(v DefaultMainVerifier)(FunctionsSupporter,bool){if v!=m{return nil,false};p,k:=m.FunctionsSupporter().(*DefaultFunctionsSupporterT);return p,k&&p==o.functions&&sourceFunctionsSupporterKnown(p)}
 a.domainsContributor=func(v DefaultMainVerifier)(*DefaultDomainsContributor,bool){if v!=m{return nil,false};p:=m.DomainsContributor();return p,p==o.domains&&sourceUserDomainKnown(p)}
 a.symbolConverter=func(v DefaultMainVerifier)(*DefaultSymbolConverterImpl,*sourceSymbolSortFactory,bool){if v!=m{return nil,nil,false};c,k:=m.SymbolConverter().(*DefaultSymbolConverterImpl);f:=m.sourceBase.sortFactory;return c,f,k&&c==m.sourceBase.symbol&&f.known(c)}
 // Selected actual pooled branch and stock-Z3 branch. No ordinary
 // compatibility fallback or raw collection projection.
 comments.comment=func(p ProverLike,c func()(string,bool))bool{
  if x,k:=p.(*_pooledVerifiersT);k&&x!=nil{return sourceAggregateComment(x.sourceAggregate,c)}
  if x,k:=p.(*Z3ProverStdIOImpl);k&&x!=nil&&c!=nil{_,k=sourceZ3BoundOperations(x);return k}
  return false
 }
 static.emit=func(p ProverLike,lines sourcewriterlist.List[string])bool{
  if x,k:=p.(*_pooledVerifiersT);k&&x!=nil{return sourceAggregateEmitAll(x.sourceAggregate,lines)}
  if x,k:=p.(*Z3ProverStdIOImpl);k&&x!=nil{return sourceZ3BoundEmitAll(x,lines)}
  return false
 }
 static.emitSettings=func(p ProverLike,lines sourcewriterlist.List[string])bool{
  if x,k:=p.(*_pooledVerifiersT);k&&x!=nil{return sourceAggregateEmitSettings(x.sourceAggregate,lines)}
  if x,k:=p.(*Z3ProverStdIOImpl);k&&x!=nil{return sourceZ3BoundEmitSettings(x,lines)}
  return false
 }
 static.staticPreamble=func(p Prover)(string,bool){x,k:=p.(*Z3ProverStdIOImpl);if !k||!sourceZ3ProverKnown(x){return "",false};return x.sourceStdIO.staticPreamble,true}
 static.randomizeSeedsOptions=func(p Prover)(sourcewriterlist.List[string],bool){x,k:=p.(*Z3ProverStdIOImpl);if !k||!sourceZ3ProverKnown(x){return sourcewriterlist.List[string]{},false};return x.sourceStdIO.seeds,true}
 wrap.declare=func(p ProverLike,d Decl)bool{
  if x,k:=p.(*_pooledVerifiersT);k&&x!=nil{return sourceAggregateDeclare(x.sourceAggregate,d)}
  if x,k:=p.(*Z3ProverStdIOImpl);k&&x!=nil{ops,k:=sourceZ3BoundOperations(x);return k&&sourceZ3ProverDeclare(x,d,ops)}
  return false
 }
 assume:=func(p ProverLike,t Term)bool{
  if x,k:=p.(*_pooledVerifiersT);k&&x!=nil{return sourceAggregateAssume(x.sourceAggregate,t)}
  if x,k:=p.(*Z3ProverStdIOImpl);k&&x!=nil{ops,k:=sourceZ3BoundOperations(x);return k&&sourceZ3ProverAssume(x,t,ops)}
  return false
 }
 a.builtinBinding.emission.assume=assume
 a.userBinding.emission.emitter.assume=assume
 w.saturate=func(p ProverLike,data sourceoption.Option[*ProverStateSaturationTimeout])bool{
  if x,k:=p.(*_pooledVerifiersT);k&&x!=nil{return sourceAggregateSaturateData(x.sourceAggregate,data)}
  if x,k:=p.(*Z3ProverStdIOImpl);k&&x!=nil{return sourceZ3BoundSaturate(x,data)}
  return false
 }
 // Previously reviewed actual direct Z3 dispatch and original static
 // preamble callback; previous pooled branch above remains the same.
 binding:=&sourceMainZ3PreambleBinding{owner:w};binding.self=binding
 if !sourceMainBindZ3PreambleIO(m,w,binding){return false}
 o.preamble=w;return true
}
func sourceMainPrepareBoundPreamble(m *DefaultMainVerifierImpl,p *silver.Program,input sourceoption.Option[string])(*sourceMainCompletePreamble,bool){
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||m.sourceMain.preamble==nil{return nil,false}
 return sourceMainPrepareCompletePreamble(m,p,input,m.sourceMain.preamble)
}
