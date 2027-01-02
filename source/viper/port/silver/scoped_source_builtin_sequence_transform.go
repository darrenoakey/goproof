// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original DefaultSequencesContributor.transformSourceDomainInstance.
package silver
import("gobra-direct/viper/deps/scalachamp";"strings";"unicode/utf8")
func ScopedSourceBuiltinSequenceDomainTransform(domain *Domain,typ *DomainType)(*Domain,bool){
    if !sourceDomainGroundTypeKnown(typ){return nil,false}
    m,k:=sourceDomainTypeFullMapView(typ);if !k{return nil,false}
    // Original typ.typVarsMap.head = iterator.next() (no added
    // separate hasNext), tuple second value then stable Int equality.
    it,k:=scalachamp.NewSourceMapPairIterator(m);if !k{return nil,false}
    pair,k:=it.Next();if !k||pair==nil{return nil,false}
    yes,k:=SourceTypeEqual(pair.Value,Int);if !k{return nil,false};if yes{return domain,ScopedSourceBuiltinDomainKnown(domain)}
    fields,_,k:=scopedSourceDomainFields(domain);if !k{return nil,false}
    // Original independent filterNot functions then axioms.
    funcs,k:=sourceDomainInstanceFilter(fields.Functions,func(f *DomainFunc)(bool,bool){
        same,k:=SourceCauseStringEqual(f.Name(),"Seq_range");return !same,k
    });if !k{return nil,false}
    fields,_,k=scopedSourceDomainFields(domain);if !k{return nil,false}
    axioms,k:=sourceDomainInstanceFilter(fields.Axioms,func(a DomainAxiom)(bool,bool){
        named,k:=a.(*NamedDomainAxiom);if !k{return true,sourceMixedDomainAxiomKnown(a)}
        if !sourceMixedDomainAxiomKnown(named){return false,false}
        name:=named.Name();if !utf8.ValidString(name){return false,false}
        // Original fixed ASCII prefix against admitted valid UTF16
        // String value; physical JDK String coder backing held.
        return !strings.HasPrefix(name,"Seq_range_"),true
    });if !k{return nil,false}
    // Original fresh copy with independent defaults and metadata.
    name:=domain.Name();fields,interpretation,k:=scopedSourceDomainFields(domain);if !k{return nil,false}
    if funcs.list.Known()&&axioms.list.Known()&&fields.TypVars.list.Known(){return sourceNewListDomainWithInterpretation(name,ScopedSourceDomainListFields{Functions:funcs.list,Axioms:axioms.list,TypVars:fields.TypVars.list},interpretation,domain.Pos(),domain.Info(),domain.ErrT())}
    if !interpretation.IsEmpty(){return nil,false}
    if ScopedSourceDomainVectorMarked(domain)&&funcs.vector.Known()&&axioms.vector.Known()&&fields.TypVars.list.Known()&&fields.TypVars.list.IsEmpty(){return NewScopedSourceVectorDomain(name,ScopedSourceDomainVectorFields{Functions:funcs.vector,Axioms:axioms.vector},domain.Pos(),domain.Info(),domain.ErrT())}
    return NewScopedSourceMixedDomain(name,ScopedSourceMixedDomainFields{Functions:funcs,Axioms:axioms,TypVars:fields.TypVars},domain.Pos(),domain.Info(),domain.ErrT())
}
