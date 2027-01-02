// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.findNecessaryTypeInstances first expression.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceDomainFunctionAxiomPair struct{application *DomainFuncApp;axiom DomainAxiom}
func sourceDomainFunctionAxiomPairs(a DomainAxiom)(sourcewriterlist.List[*sourceDomainFunctionAxiomPair],bool){
    if !sourcePureFunctionNodeOwned(a){return sourcewriterlist.List[*sourceDomainFunctionAxiomPair]{},false}
    exp:=a.Exp()
    rule:=&sourceChopperVisitorRule[*sourceDomainFunctionAxiomPair]{
        defined:func(n Node)bool{_,k:=n.(*DomainFuncApp);return k},
        apply:func(n Node)(*sourceDomainFunctionAxiomPair,bool){x,k:=n.(*DomainFuncApp);if !k||!sourcePureFunctionNodeOwned(x){return nil,false};return &sourceDomainFunctionAxiomPair{x,a},true},
    }
    return sourceChopperDeepCollect(exp,nil,rule)
}
func sourceDomainFunctionAxiomMap(p *Program)(scalachamp.Map[string,sourcewriterlist.List[*sourceDomainFunctionAxiomPair]],bool){
    var no scalachamp.Map[string,sourcewriterlist.List[*sourceDomainFunctionAxiomPair]]
    fields,k:=ScopedSourceProgramFieldsOf(p);if !k{return no,false}
    // Original complete nested domains.flatMap(d => d.axioms.flatMap
    // (a => a.exp.deepCollect(...))) retaining concrete receiver family.
    pairs,k:=sourcewriterlist.FlatMapSeqIteratorQualified(fields.Domains,func(d *Domain)(sourcewriterlist.List[*sourceDomainFunctionAxiomPair],sourcewritervec.SourceWriterEffectVector[*sourceDomainFunctionAxiomPair],bool){
        var noL sourcewriterlist.List[*sourceDomainFunctionAxiomPair];var noV sourcewritervec.SourceWriterEffectVector[*sourceDomainFunctionAxiomPair]
        f,_,k:=scopedSourceDomainFields(d);if !k{return noL,noV,false}
        if f.Axioms.list.Known(){v,k:=sourcewriterlist.FlatMapListIteratorQualified(f.Axioms.list,sourceDomainFunctionAxiomPairs);return v,noV,k}
        v,k:=sourceFittingVectorFlatMap(f.Axioms.vector,func(a DomainAxiom)(SourceDomainSeq[*sourceDomainFunctionAxiomPair],bool){r,k:=sourceDomainFunctionAxiomPairs(a);return SourceDomainSeqList(r),k});return noL,v,k
    });if !k{return no,false}
    // Original groupBy only after full pair traversal. String
    // value-hash/equality selected; actual String reference identity
    // is not inferred from Go text if implementation demands it.
    keys,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false});if !k{return no,false}
    return sourcewriterlist.GroupBy(pairs,keys,func(pair *sourceDomainFunctionAxiomPair)(string,bool){
        if pair==nil||!sourcePureFunctionNodeOwned(pair.application)||!sourcePureFunctionNodeOwned(pair.axiom){return "",false}
        name:=pair.application.Funcname();_,k:=scalavalue.ScalaUTF16StringHash(name);return name,k
    })
}
