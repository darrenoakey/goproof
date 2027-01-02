// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected DependencyAnalysisAxiomInfo and Tuple2 key.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
type sourceUserDomainAxiomPair struct{term Term;info *DependencyAnalysisAxiomInfo}
func sourceUserDomainAxiomPairKnown(p *sourceUserDomainAxiomPair)bool{return p!=nil&&sourceBuiltinAxiomTermKeyKnown(p.term)&&sourceAnalysisAxiomInfoKnown(p.info)}
func sourceUserDomainAxiomInfoHash(info *DependencyAnalysisAxiomInfo)(uint32,bool){
    if !sourceAnalysisAxiomInfoKnown(info){return 0,false}
    analysis,k:=scalavalue.ScalaCaseClassValueHash("NoopAnalysisInfos");if !k{return 0,false}
    member,k:=scalavalue.ScalaUTF16StringHash(info.sourceAxiomInfo.member);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DependencyAnalysisAxiomInfo",analysis,member)
}
func sourceUserDomainAxiomInfoEqual(a,b *DependencyAnalysisAxiomInfo)(bool,bool){
    if !sourceAnalysisAxiomInfoKnown(a)||!sourceAnalysisAxiomInfoKnown(b){return false,false}
    if a==b{return true,true}
    if a.sourceAxiomInfo.info!=b.sourceAxiomInfo.info{return false,false}
    return silver.SourceCauseStringEqual(a.sourceAxiomInfo.member,b.sourceAxiomInfo.member)
}
func sourceUserDomainAxiomPairOps(w *sourceTermKeyEffects)(*scalachamp.Ops[*sourceUserDomainAxiomPair],bool){
    if !w.known(){return nil,false}
    return scalachamp.NewOps(func(p *sourceUserDomainAxiomPair)(uint32,bool){
        if !sourceUserDomainAxiomPairKnown(p){return 0,false}
        term,k:=sourceBuiltinAxiomTermHash(p.term,w);if !k{return 0,false}
        info,k:=sourceUserDomainAxiomInfoHash(p.info);if !k{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("Tuple2",term,info)
    },func(a,b *sourceUserDomainAxiomPair)(bool,bool){
        if !sourceUserDomainAxiomPairKnown(a)||!sourceUserDomainAxiomPairKnown(b){return false,false}
        if a==b{return true,true}
        same,k:=sourceBuiltinAxiomTermEqual(a.term,b.term,w);if !k||!same{return same,k}
        return sourceUserDomainAxiomInfoEqual(a.info,b.info)
    },func(a,b *sourceUserDomainAxiomPair)(bool,bool){return a==b,sourceUserDomainAxiomPairKnown(a)&&sourceUserDomainAxiomPairKnown(b)})
}
