// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// DefaultMainVerifier.scala283–292 exact independent pooled receivers
// through post-verification preamble. Method futures remain held.
package silicon
import "strings"
func sourceMainPostPooled(m *DefaultMainVerifierImpl)(*sourceAggregateOwner,bool){
 manager,k:=m.VerificationPoolManager_().(*DefaultVerificationPoolManager);if !k||!sourceVerificationPoolKnown(manager){return nil,false}
 pooled,k:=manager.PooledVerifiers().(*_pooledVerifiersT);if !k||pooled==nil{return nil,false}
 o:=pooled.sourceAggregate;return o,sourceAggregateBaseKnown(o,&pooled.ProverLikeBase)&&o.main==m
}
func sourceMainEmitPooledPostPreamble(p *sourceMainVerifiedMemberPhases,w *sourcePostVerificationSymbolsWitness)bool{
 if p==nil||p.self!=p||p.main==nil||p.pooledStarted||!p.main.sourceMain.verificationStarted||!w.known(p.main){return false}
 m:=p.main;p.pooledStarted=true
 sink,k:=sourceMainPostPooled(m);if !k||!sourceAggregateComment(sink,func()(string,bool){return strings.Repeat("-",60),true}){return false}
 sink,k=sourceMainPostPooled(m);if !k||!sourceAggregateComment(sink,func()(string,bool){return "Begin function- and predicate-related preamble",true}){return false}
 // Original independent supporter receivers before pooled argument,
 // then actual selected no-op declareSortsAfterVerification bodies.
 pred,k:=m.PredicateSupporter().(*PredicateSupporterObjT);if !k||!sourcePredicateSupporterKnown(pred)||pred!=m.sourceMain.predicate{return false}
 sink,k=sourceMainPostPooled(m);if !k{return false}
 funcs,k:=m.FunctionsSupporter().(*DefaultFunctionsSupporterT);if !k||!sourceFunctionsSupporterKnown(funcs)||funcs!=m.sourceMain.functions{return false}
 sink,k=sourceMainPostPooled(m);if !k{return false}
 pred,k=m.PredicateSupporter().(*PredicateSupporterObjT);if !k{return false}
 sink,k=sourceMainPostPooled(m);if !k||!sourcePostVerificationDeclareSymbols(pred,sink,w){return false}
 funcs,k=m.FunctionsSupporter().(*DefaultFunctionsSupporterT);if !k{return false}
 sink,k=sourceMainPostPooled(m);if !k||!sourcePostVerificationDeclareSymbols(funcs,sink,w){return false}
 // Actual predicate no-op emitAxiomsAfterVerification.
 pred,k=m.PredicateSupporter().(*PredicateSupporterObjT);if !k||!sourcePredicateSupporterKnown(pred)||pred!=m.sourceMain.predicate{return false}
 sink,k=sourceMainPostPooled(m);if !k{return false}
 funcs,k=m.FunctionsSupporter().(*DefaultFunctionsSupporterT);if !k{return false}
 sink,k=sourceMainPostPooled(m);if !k||!sourcePostVerificationEmitFunctionAxioms(funcs,sink,w){return false}
 sink,k=sourceMainPostPooled(m);if !k||!sourceAggregateComment(sink,func()(string,bool){return "End function- and predicate-related preamble",true}){return false}
 sink,k=sourceMainPostPooled(m);if !k||!sourceAggregateComment(sink,func()(string,bool){return strings.Repeat("-",60),true}){return false}
 p.pooledComplete=true;return true
}
