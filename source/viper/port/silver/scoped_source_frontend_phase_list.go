// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Frontend.scala DefaultPhases constructor and ViperAstProvider.scala
// independent overriding Seq literal. Actual bound callback receiver.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func(b *DefaultPhasesBase)sourceInitDefaultPhases(){
 self:=b.Self().(DefaultPhases)
 b.parsingPhase=NewPhase("Parsing",self.Parsing2)
 b.semanticAnalysisPhase=NewPhase("Semantic Analysis",self.SemanticAnalysis2)
 b.translationPhase=NewPhase("Translation",self.Translation2)
 b.consistencyCheckPhase=NewPhase("Consistency Check",self.ConsistencyCheck2)
 b.verificationPhase=NewPhase("Verification",self.Verification2)
 b.sourceDefaultPhases=sourcewriterlist.Literal(b.parsingPhase,b.semanticAnalysisPhase,b.translationPhase,b.consistencyCheckPhase,b.verificationPhase)
 b.sourceDefaultPhaseSelf=self
}
func(b *DefaultPhasesBase)sourceFrontendPhases()(sourcewriterlist.List[*Phase],bool,bool){
 v:=b.sourceDefaultPhases
 if !v.Known(){return v,b.sourceDefaultPhaseSelf!=nil,false}
 if b.Self()!=b.sourceDefaultPhaseSelf{return v,true,false}
 if !sourceProgramListMatches(v,[]*Phase{b.parsingPhase,b.semanticAnalysisPhase,b.translationPhase,b.consistencyCheckPhase,b.verificationPhase}){return v,true,false}
 if b.sourceAPIPhaseSelf!=nil{
  api:=b.sourceAPIPhaseOverride
  if b.Self()!=b.sourceAPIPhaseSelf||!api.Known(){return api,true,false}
  return api,true,sourceProgramListMatches(api,[]*Phase{b.consistencyCheckPhase,b.verificationPhase})
 }
 return v,true,true
}
func(x *ViperAstProvider)sourceFrontendPhases()(sourcewriterlist.List[*Phase],bool,bool){
 v:=x.sourcePhaseOverride
 if !v.Known(){return v,x.sourceDefaultPhaseSelf!=nil,false}
 if _,marked,k:=x.DefaultPhasesBase.sourceFrontendPhases();!marked||!k{return v,true,false}
 if _,k:=x.DefaultFrontendBase.sourceStateFields();!k{return v,true,false}
 return v,true,sourceProgramListMatches(v,x.phasesOverride)&&sourceProgramListMatches(v,[]*Phase{x.parsingPhase,x.semanticAnalysisPhase,x.translationPhase,x.consistencyCheckPhase})
}
