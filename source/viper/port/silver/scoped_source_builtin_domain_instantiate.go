// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original BuiltinDomainsContributor.instantiateWithDomain callback:
// actual substitute/distinct, deliberately no getInstanceMembers filter.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceBuiltinDomainInstanceRegion[A Node](src SourceDomainSeq[A],d *DomainType,p *Program,ops *scalachamp.Ops[A])(SourceDomainSeq[A],bool){
    var no SourceDomainSeq[A]
    mapped,k:=sourceLibrarySeqMap(src,func(n A)(A,bool){
        var no A
        sub,k:=sourceDomainInstanceTypeSub(d);if !k{return no,false}
        result,k:=sourceDomainInstanceSubstitute(n,sub,p);if !k{return no,false}
        actual,k:=result.(A);return actual,k
    });if !k{return no,false}
    return sourceDomainInstanceDistinct(mapped,ops)
}
func ScopedSourceBuiltinDomainInstantiate(p *Program,domain *Domain,d *DomainType)(*Domain,bool){
    if _,k:=ScopedSourceProgramFieldsOf(p);!k||!sourceDomainGroundTypeKnown(d){return nil,false}
    fields,_,k:=scopedSourceDomainFields(domain);if !k{return nil,false}
    funcOps,k:=scalachamp.NewOps(sourceChopperDomainFuncHash,func(a,b *DomainFunc)(bool,bool){return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))},func(a,b *DomainFunc)(bool,bool){return a==b,scopedSourceDomainFuncKnown(a)&&scopedSourceDomainFuncKnown(b)});if !k{return nil,false}
    functions,k:=sourceBuiltinDomainInstanceRegion(fields.Functions,d,p,funcOps);if !k{return nil,false}
    fields,_,k=scopedSourceDomainFields(domain);if !k{return nil,false}
    axOps,k:=scalachamp.NewOps(sourceChopperAxiomHash,func(a,b DomainAxiom)(bool,bool){return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))},func(a,b DomainAxiom)(bool,bool){return a==b,sourceMixedDomainAxiomKnown(a)&&sourceMixedDomainAxiomKnown(b)});if !k{return nil,false}
    axioms,k:=sourceBuiltinDomainInstanceRegion(fields.Axioms,d,p,axOps);if !k{return nil,false}
    // Original sourceDomain.copy(functions=,axioms=) fresh copy with
    // defaults from actual retained name/typVars/interpretations and
    // independent second metadata list pos/info/errT.
    name:=domain.Name();fields,interpretation,k:=scopedSourceDomainFields(domain);if !k{return nil,false}
    if functions.list.Known()&&axioms.list.Known()&&fields.TypVars.list.Known(){
        return sourceNewListDomainWithInterpretation(name,ScopedSourceDomainListFields{Functions:functions.list,Axioms:axioms.list,TypVars:fields.TypVars.list},interpretation,domain.Pos(),domain.Info(),domain.ErrT())
    }
    if !interpretation.IsEmpty(){return nil,false}
    if ScopedSourceDomainVectorMarked(domain)&&functions.vector.Known()&&axioms.vector.Known()&&fields.TypVars.list.Known()&&fields.TypVars.list.IsEmpty(){
        return NewScopedSourceVectorDomain(name,ScopedSourceDomainVectorFields{Functions:functions.vector,Axioms:axioms.vector},domain.Pos(),domain.Info(),domain.ErrT())
    }
    return NewScopedSourceMixedDomain(name,ScopedSourceMixedDomainFields{Functions:functions,Axioms:axioms,TypVars:fields.TypVars},domain.Pos(),domain.Info(),domain.ErrT())
}
