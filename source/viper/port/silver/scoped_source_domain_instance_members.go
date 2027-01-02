// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.scala21–37 getInstanceMembers.
package silver
import "gobra-direct/viper/deps/scalachamp"
type sourceDomainInstanceMembersPair struct{
    functions SourceDomainSeq[*DomainFunc]
    axioms SourceDomainSeq[DomainAxiom]
}
func sourceDomainInstanceTypeSub(d *DomainType)(sourceTypeSubstitution,bool){
    var no sourceTypeSubstitution
    switch{
    case ScopedSourceEmptyDomainTypeMarked(d):if !scopedSourceEmptyDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{map0:d.sourceEmptyDomainType.full},true
    case ScopedSourceDomainTypeMarked(d):if !scopedSourceDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{map1:ScopedSourceDomainTypeMap1{owner:d.sourceDomainType.full}},true
    case ScopedSourceListDomainTypeMarked(d):if !scopedSourceListDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{mapN:d.sourceListDomainType.full},true
    case ScopedSourceVectorDomainTypeMarked(d):if !scopedSourceVectorDomainTypeKnown(d){return no,false};return sourceTypeSubstitution{mapN:d.sourceVectorDomainType.full},true
    default:return no,false
    }
}
func sourceDomainInstanceMembersRegion[A Node](src SourceDomainSeq[A],d *DomainType,p *Program,w *sourceProgramGroundTypeWitness,ops *scalachamp.Ops[A])(SourceDomainSeq[A],bool){
    var no SourceDomainSeq[A]
    // Original full member map before independent filter. Each
    // substitute callback independently evaluates dt.typVarsMap.
    mapped,k:=sourceLibrarySeqMap(src,func(n A)(A,bool){
        var no A
        sub,k:=sourceDomainInstanceTypeSub(d);if !k{return no,false}
        actual,k:=sourceDomainInstanceSubstitute(n,sub,p);if !k{return no,false}
        v,k:=actual.(A);return v,k
    });if !k{return no,false}
    filtered,k:=sourceDomainInstanceFilter(mapped,func(n A)(bool,bool){
        // Original left collectGroundTypes before independently
        // demanding Program.groundTypeInstances for each predicate.
        typeOps,k:=sourceDomainGroundTypeOps();if !k{return false,false}
        left,k:=sourceDomainGroundCollect(n,p,typeOps);if !k{return false,false}
        right,k:=sourceProgramGroundTypeInstances(p,w);if !k{return false,false}
        return scalachamp.SourceSetSubsetOf(left,right)
    });if !k{return no,false}
    // Complete filter before independent distinct source builder.
    return sourceDomainInstanceDistinct(filtered,ops)
}
func sourceDomainInstanceMembers(p *Program,d *DomainType,w *sourceProgramGroundTypeWitness)(*sourceDomainInstanceMembersPair,bool){
    if !sourceDomainGroundTypeKnown(d)||!w.known(){return nil,false}
    domain,k:=sourceDomainGroundFindDomain(p,d.DomainName());if !k{return nil,false}
    fields,_,k:=scopedSourceDomainFields(domain);if !k{return nil,false}
    funcOps,k:=scalachamp.NewOps(sourceChopperDomainFuncHash,func(a,b *DomainFunc)(bool,bool){return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))},func(a,b *DomainFunc)(bool,bool){return a==b,scopedSourceDomainFuncKnown(a)&&scopedSourceDomainFuncKnown(b)});if !k{return nil,false}
    funcs,k:=sourceDomainInstanceMembersRegion(fields.Functions,d,p,w,funcOps);if !k{return nil,false}
    // Original independent domain.axioms getter after whole function
    // expression, not reuse prior source collection observation.
    fields,_,k=scopedSourceDomainFields(domain);if !k{return nil,false}
    axOps,k:=scalachamp.NewOps(sourceChopperAxiomHash,func(a,b DomainAxiom)(bool,bool){return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))},func(a,b DomainAxiom)(bool,bool){return a==b,sourceMixedDomainAxiomKnown(a)&&sourceMixedDomainAxiomKnown(b)});if !k{return nil,false}
    axioms,k:=sourceDomainInstanceMembersRegion(fields.Axioms,d,p,w,axOps);if !k{return nil,false}
    return &sourceDomainInstanceMembersPair{functions:funcs,axioms:axioms},true
}
