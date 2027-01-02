// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original concrete DefaultMainVerifier.verify selected source chain.
// Actual empty methods/CFGs, qualified member/provider effects only.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")

type sourceMainVerifySelectedWitness struct{
 self *sourceMainVerifySelectedWitness
 main *DefaultMainVerifierImpl
 members *sourceMainMemberVerificationEffects
 post *sourcePostVerificationSymbolsWitness
 finish *sourceMainVerifyFinishWitness
 methods *sourceMainMethodTaskWitness
}
func(w *sourceMainVerifySelectedWitness)known(m *DefaultMainVerifierImpl)bool{
 return w!=nil&&w.self==w&&w.main==m&&m!=nil&&sourceMainVerifierKnown(&m.DefaultMainVerifierBase)&&w.members!=nil&&w.members.self==w.members&&w.members.main==m&&w.post.known(m)&&w.finish.known(m)&&(w.methods==nil||(w.methods.self==w.methods&&w.methods.main==m&&w.methods.members==w.members))
}
func sourceMainVerifySelected(m *DefaultMainVerifierImpl,original *silver.Program,cfgs sourcewriterlist.List[*silver.SilverCfg],input sourceoption.Option[string],w *sourceMainVerifySelectedWitness)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult]
 if !w.known(m)||!cfgs.Known()||!input.Known(){return no,false}
 p,k:=sourceMainVerifyMemberPhases(m,original,input,w.members);if !k{return no,false}
 if !sourceMainEmitPooledPostPreamble(p,w.post){return no,false}
 if w.methods!=nil{results,k:=sourceMainMethodTaskResults(p,cfgs,w.methods);if !k{return no,false};return sourceMainFinishMethodResults(p,results,input,w.finish)}
 return sourceMainFinishEmptyTasks(p,cfgs,input,w.finish)
}
