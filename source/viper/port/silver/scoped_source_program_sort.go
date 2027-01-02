// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Gobra Translator.sortAst selected Program and Domain collections.
// Scala SeqOps.sorted (2.13.18,719–736), Apache License 2.0; JDK21
// Arrays.sort stable TimSort existing source helper. Source physical
// backing and native key pretty printing remain separately held.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/timsort"
)
func sourceSortList[A any](v sourcewriterlist.List[A],compare func(A,A)int)sourcewriterlist.List[A]{
    result,known:=sourcewriterlist.Sorted(v,compare)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted List"})};return result
}
func sourceSortVector[A any](v sourcewritervec.SourceWriterEffectVector[A],compare func(A,A)int)sourcewritervec.SourceWriterEffectVector[A]{
    if !v.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Vector"})}
    n:=v.Len()
    if !timsort.SourceLength(n){panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Vector"})}
    // Actual length-one head; no array or comparator callback.
    var xs []A
    if n==1{xs=[]A{v.At(0)}}else if n>1{xs=v.Values();timsort.Sort(xs,compare)}
    result,known:=sourcewritervec.BuildFrom(v,xs)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Vector builder"})}
    return result
}
func sourceSortDomainSeq[A any](v SourceDomainSeq[A],compare func(A,A)int)SourceDomainSeq[A]{
    if !v.known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Domain Seq"})}
    if v.list.Known(){return SourceDomainSeqList(sourceSortList(v.list,compare))}
    return SourceDomainSeqVector(sourceSortVector(v.vector,compare))
}
func sourceSortDomain(d *Domain,fnCompare func(*DomainFunc,*DomainFunc)int,axCompare func(DomainAxiom,DomainAxiom)int)*Domain{
    // Original name constructor argument before funcs sorted, then
    // axioms sorted, independent typVars, and metadata second list.
    name:=d.Name()
    var result *Domain;var known bool
    switch{
    case ScopedSourceDomainVectorMarked(d):
        f,ok:=ScopedSourceDomainVectorFieldsOf(d);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Domain Vector"})}
        functions:=sourceSortVector(f.Functions,fnCompare)
        axioms:=sourceSortVector(f.Axioms,axCompare)
        result,known=NewScopedSourceVectorDomain(name,ScopedSourceDomainVectorFields{Functions:functions,Axioms:axioms},d.Pos(),d.Info(),d.ErrT())
    case ScopedSourceDomainListMarked(d):
        f,ok:=ScopedSourceDomainListFieldsOf(d);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Domain List"})}
        functions:=sourceSortList(f.Functions,fnCompare)
        axioms:=sourceSortList(f.Axioms,axCompare)
        result,known=NewScopedSourceListDomain(name,ScopedSourceDomainListFields{Functions:functions,Axioms:axioms,TypVars:f.TypVars},d.Pos(),d.Info(),d.ErrT())
    case ScopedSourceDomainMixedMarked(d):
        f,ok:=scopedSourceMixedDomainFields(d);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Domain mixed"})}
        functions:=sourceSortDomainSeq(f.Functions,fnCompare)
        axioms:=sourceSortDomainSeq(f.Axioms,axCompare)
        result,known=NewScopedSourceMixedDomain(name,ScopedSourceMixedDomainFields{Functions:functions,Axioms:axioms,TypVars:f.TypVars},d.Pos(),d.Info(),d.ErrT())
    }
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Domain constructor"})};return result
}
func ScopedSourceSortProgram(p *Program,compareNames func(string,string)int,compareAxioms func(DomainAxiom,DomainAxiom)int)*Program{
    f,known:=ScopedSourceProgramFieldsOf(p)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Program"})}
    domains:=sourcewriterlist.Map(f.Domains,func(d *Domain)*Domain{
        return sourceSortDomain(d,func(a,b *DomainFunc)int{return compareNames(a.Name(),b.Name())},compareAxioms)
    })
    sortedDomains:=sourceSortList(domains,func(a,b *Domain)int{return compareNames(a.Name(),b.Name())})
    fields:=sourceSortList(f.Fields,func(a,b *Field)int{return compareNames(a.Name(),b.Name())})
    functions:=sourceSortList(f.Functions,func(a,b *Function)int{return compareNames(a.Name(),b.Name())})
    predicates:=sourceSortList(f.Predicates,func(a,b *Predicate)int{return compareNames(a.Name(),b.Name())})
    methods:=sourceSortList(f.Methods,func(a,b *Method)int{return compareNames(a.Name(),b.Name())})
    extensions:=sourceSortList(f.Extensions,func(a,b ExtensionMember)int{return compareNames(a.Name(),b.Name())})
    result,known:=NewScopedSourceProgram(ScopedSourceProgramFields{Domains:sortedDomains,Fields:fields,Functions:functions,Predicates:predicates,Methods:methods,Extensions:extensions},p.Pos(),p.Info(),p.ErrT())
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source sorted Program constructor"})};return result
}
