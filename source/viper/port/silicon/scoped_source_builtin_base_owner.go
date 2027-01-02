// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original BuiltinDomainsContributor source base eager fields/lifetime.
package silicon
import "gobra-direct/viper/silver"
type sourceBuiltinDomainOwner struct{
    self BuiltinDomainsContributor
    base *BuiltinDomainsContributorBase
    sorts *sourceBuiltinOrderedSet[Sort]
    functions *sourceBuiltinOrderedSet[*DomainFun]
    axioms *sourceBuiltinOrderedSet[Term]
    sortWitness *sourceBuiltinOrderedWitness[Sort]
    functionWitness *sourceBuiltinOrderedWitness[*DomainFun]
    axiomWitness *sourceBuiltinOrderedWitness[Term]
}
func sourceBuiltinDomainBase(x BuiltinDomainsContributor)*BuiltinDomainsContributorBase{
    switch v:=x.(type){
    case *DefaultSetsContributor:if v!=nil{return &v.BuiltinDomainsContributorBase}
    case *DefaultSequencesContributor:if v!=nil{return &v.BuiltinDomainsContributorBase}
    case *DefaultMultisetsContributor:if v!=nil{return &v.BuiltinDomainsContributorBase}
    case *DefaultMapsContributor:if v!=nil{return &v.BuiltinDomainsContributorBase}
    };return nil
}
func sourceBuiltinDomainKnown(x BuiltinDomainsContributor)bool{
    b:=sourceBuiltinDomainBase(x);if b==nil||b.sourceBuiltin==nil||b.Self()!=x{return false}
    o:=b.sourceBuiltin
    return o.self==x&&o.base==b&&o.sorts.known()&&o.functions.known()&&o.axioms.known()&&o.sortWitness.known()&&o.functionWitness.known()&&o.axiomWitness.known()
}
func(b *BuiltinDomainsContributorBase)requireOrdinaryBuiltinDomains(){if b.sourceBuiltin!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source BuiltinDomainsContributor native entry held"})}}
func sourceBuiltinDomainInit(x BuiltinDomainsContributor,sorts *sourceBuiltinOrderedWitness[Sort],functions *sourceBuiltinOrderedWitness[*DomainFun],axioms *sourceBuiltinOrderedWitness[Term])bool{
    b:=sourceBuiltinDomainBase(x)
    if b==nil||b.sourceBuiltin!=nil||!sorts.known()||!functions.known()||!axioms.known(){return false}
    b.InitSelf(x)
    // Original sourceUrl and symbolConverter lazies untouched.
    // Original three independent eager module/empty or apply() calls.
    s,k:=sourceBuiltinOrderedEmpty(sorts);if !k{return false}
    f,k:=sourceBuiltinOrderedEmpty(functions);if !k{return false}
    a,k:=sourceBuiltinOrderedEmpty(axioms);if !k{return false}
    // Technical canonical erased identity witnesses across different
    // typed views; never infer singleton identity from zero size.
    same,k:=sorts.same(s.canonical,f.canonical);if !k||!same{return false}
    same,k=sorts.same(s.canonical,a.canonical);if !k||!same{return false}
    o:=&sourceBuiltinDomainOwner{self:x,base:b,sorts:s,functions:f,axioms:a,sortWitness:sorts,functionWitness:functions,axiomWitness:axioms}
    b.sourceBuiltin=o;return sourceBuiltinDomainKnown(x)
}
func sourceBuiltinDomainReset(x BuiltinDomainsContributor)bool{
    if !sourceBuiltinDomainKnown(x){return false}
    o:=sourceBuiltinDomainBase(x).sourceBuiltin
    s,k:=sourceBuiltinOrderedEmpty(o.sortWitness);if !k{return false};o.sorts=s
    f,k:=sourceBuiltinOrderedEmpty(o.functionWitness);if !k{return false};o.functions=f
    a,k:=sourceBuiltinOrderedEmpty(o.axiomWitness);if !k{return false};o.axioms=a
    return true
}
