// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// DefaultMainVerifier.scala189–282 original ordered verification
// prefix through selected function/predicate phases and direct stop.
// Worker method phase and later post-verification effects remain held.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")

type sourceMainVerifiedMemberPhases struct{
 self *sourceMainVerifiedMemberPhases
 main *DefaultMainVerifierImpl
 preamble *sourceMainCompletePreamble
 functionResults,predicateResults sourcewriterlist.List[VerificationResult]
 pooledStarted,pooledComplete bool
 finishStarted,finishComplete bool
 methodTasksStarted,methodTasksComplete bool
}
func sourceMainVerifyMemberPhases(m *DefaultMainVerifierImpl,original *silver.Program,input sourceoption.Option[string],w *sourceMainMemberVerificationEffects)(*sourceMainVerifiedMemberPhases,bool){
 if m==nil||!sourceMainVerifierKnown(&m.DefaultMainVerifierBase)||w==nil||w.self!=w||w.main!=m||m.sourceMain.preamble==nil||m.sourceMain.verificationStarted{return nil,false}
 // Technical one-shot source admission; no duplicate prior effects
 // if a later source operation is unavailable.
 m.sourceMain.verificationStarted=true
 preamble,k:=sourceMainPrepareBoundPreamble(m,original,input);if !k{return nil,false}
 if !w.known(m,preamble.program){return nil,false}
 funcs,k:=sourceMainVerifyFunctions(m,preamble.program,preamble.data,w);if !k{return nil,false}
 preds,k:=sourceMainVerifyPredicates(m,preamble.program,preamble.data,w);if !k{return nil,false}
 // Original independent decider.prover.stop receiver after both
 // complete strict lists, on actual same direct selected prover.
 decider,k:=m.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(decider){return nil,false}
 prover,k:=decider.Prover().(*Z3ProverStdIOImpl);if !k||prover!=decider.sourceDecider.prover||!sourceZ3StopBound(prover){return nil,false}
 r:=&sourceMainVerifiedMemberPhases{main:m,preamble:preamble,functionResults:funcs,predicateResults:preds};r.self=r
 return r,true
}
