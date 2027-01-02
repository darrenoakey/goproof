// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original DefaultMainVerifier.scala153–157 actual by-name content.
package silicon
import "gobra-direct/viper/rt"
type sourceAllProversCommentEffects struct{
 self *sourceAllProversCommentEffects
 verifier DefaultMainVerifier
 decider func(DefaultMainVerifier)(Decider,bool)
 prover func(Decider)(Prover,bool)
 poolManager func(DefaultMainVerifier)(VerificationPoolManager,bool)
 pooled func(VerificationPoolManager)(DefaultPooledVerifiers,bool)
 comment func(ProverLike,func()(string,bool))bool
}
func(w *sourceAllProversCommentEffects)known(v DefaultMainVerifier)bool{return w!=nil&&w.self==w&&v!=nil&&w.verifier==v&&w.decider!=nil&&w.prover!=nil&&w.poolManager!=nil&&w.pooled!=nil&&w.comment!=nil}
func sourceAllProversComment(receiver AllProvers,content func()(string,bool),w *sourceAllProversCommentEffects)bool{
 p,k:=receiver.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(p.mainVerifier)||content==nil{return false}
 // Original per-call lazy val c=content, same cell captured for
 // both by-name actual comments; no eager content evaluation.
 var lazyC rt.Lazy[string];sourceKnown:=false
 c:=func()(string,bool){
  return lazyC.GetQualified(func()(string,bool){text,k:=content();if !k{return "",false};sourceKnown=true;return text,true},func(string)bool{return sourceKnown})
 }
 d,k:=w.decider(p.mainVerifier);if !k||d==nil{return false}
 prover,k:=w.prover(d);if !k||prover==nil||!w.comment(prover,c){return false}
 manager,k:=w.poolManager(p.mainVerifier);if !k||manager==nil{return false}
 pooled,k:=w.pooled(manager);if !k||pooled==nil||!w.comment(pooled,c){return false}
 return true
}
