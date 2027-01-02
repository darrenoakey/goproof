// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit.scala44–45,255–256 actual Phase1Data
// case class primary fields, selected debug=false and retained source lists.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourcePhase1DataWitness struct{
 self *sourcePhase1DataWitness
 companion,class func()bool
 debug func()(bool,bool)
}
func(w *sourcePhase1DataWitness)known()bool{return w!=nil&&w.self==w&&w.companion!=nil&&w.class!=nil&&w.debug!=nil}
type sourcePhase1DataOwner struct{
 self *Phase1Data;w *sourcePhase1DataWitness
 sPre *State
 bcsPre,pcsPre sourcewriterlist.List[*sourcePathAssumptionNode]
 bcsPreExp sourcewriterlist.List[*sourcePathBranchExp]
 pcsPreExp sourceoption.Option[*sourceBuiltinOrderedSet[DebugExp]]
}
func sourcePhase1DataKnown(p *Phase1Data)bool{
 if p==nil||p.sourcePhase1==nil{return false};o:=p.sourcePhase1
 return o.self==p&&o.w.known()&&sourceSpecificationStateKnown(o.sPre)&&o.bcsPre.Known()&&o.pcsPre.Known()&&o.bcsPreExp.Known()&&o.pcsPreExp.Known()&&o.pcsPreExp.IsEmpty()
}
func(p *Phase1Data)requireOrdinaryPhase1Data(){if p.sourcePhase1!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Phase1Data raw projection held"})}}
func sourcePhase1DataNew(s *State,recorded *DefaultRecordedPathConditions,nodes *sourceRecordedNodeWitness,w *sourcePhase1DataWitness)(*Phase1Data,bool){
 if !w.known()||!sourceSpecificationStateKnown(s)||!nodes.known(recorded)||!w.companion(){return nil,false}
 // Original companion before independent s2a and actual three
 // property occurrences, followed by Option.when(debugOn) false.
 bcs,k:=sourceRecordedBranchNodes(recorded,nodes);if !k{return nil,false}
 exp:=recorded.sourceRecorded.branchExps
 pcs,k:=sourceRecordedAssumptionNodes(recorded,nodes);if !k{return nil,false}
 debug,k:=w.debug();if !k||debug{return nil,false}
 opt:=sourceoption.None[*sourceBuiltinOrderedSet[DebugExp]]()
 if !w.class(){return nil,false}
 p:=&Phase1Data{};p.sourcePhase1=&sourcePhase1DataOwner{self:p,w:w,sPre:s,bcsPre:bcs,pcsPre:pcs,bcsPreExp:exp,pcsPreExp:opt}
 return p,sourcePhase1DataKnown(p)
}
