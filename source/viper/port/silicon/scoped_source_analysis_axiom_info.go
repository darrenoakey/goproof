// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import "gobra-direct/viper/silver"

type sourceAnalysisAxiomWitness struct{
    self *sourceAnalysisAxiomWitness
    companion func()bool
    caseClass func()bool
}
type sourceAnalysisAxiomOwner struct{
    self *DependencyAnalysisAxiomInfo
    info *NoopAnalysisInfosT
    member string
    witness *sourceAnalysisAxiomWitness
}
func sourceAnalysisAxiomInfoKnown(x *DependencyAnalysisAxiomInfo)bool{
    if x==nil||x.sourceAxiomInfo==nil{return false}
    o:=x.sourceAxiomInfo
    return o.self==x&&o.info!=nil&&o.info.sourceNoop!=nil&&sourceNoopAnalysisKnown(o.info,o.info.sourceNoop.witness)&&x.analysisInfos==o.info&&x.memberStr==o.member&&o.witness!=nil&&o.witness.self==o.witness
}
func(x *DependencyAnalysisAxiomInfo)requireSourceAxiomInfo(){
    if x.sourceAxiomInfo!=nil&&!sourceAnalysisAxiomInfoKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source DependencyAnalysisAxiomInfo"})}
}
// The original apply receiver precedes the actual analysis-info and memberStr
// argument demands. Their evaluations remain independent even for Noop.
func sourceAnalysisAxiomInfoApply(w *sourceAnalysisAxiomWitness,info func()(*NoopAnalysisInfosT,bool),member func()(string,bool))(*DependencyAnalysisAxiomInfo,bool){
    if w==nil||w.self!=w||w.companion==nil||!w.companion()||info==nil||member==nil{return nil,false}
    i,k:=info();if !k||i==nil||i.sourceNoop==nil||!sourceNoopAnalysisKnown(i,i.sourceNoop.witness){return nil,false}
    s,k:=member();if !k{return nil,false}
    if w.caseClass==nil||!w.caseClass(){return nil,false}
    x:=&DependencyAnalysisAxiomInfo{analysisInfos:i,memberStr:s}
    x.sourceAxiomInfo=&sourceAnalysisAxiomOwner{x,i,s,w}
    return x,sourceAnalysisAxiomInfoKnown(x)
}
