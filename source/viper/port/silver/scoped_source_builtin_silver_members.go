// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainsContributor selected actual Domain and
// DomainFunc source field demands, typed foreach with retained family.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourceBuiltinDomainConcrete(d *DomainType)(bool,bool){return sourceSelectedTypeConcrete(d)}
func ScopedSourceBuiltinDomainFuncKnown(f *DomainFunc)bool{return scopedSourceDomainFuncKnown(f)}
func ScopedSourceBuiltinDomainFuncInterpretationEmpty(f *DomainFunc)(bool,bool){
    if !scopedSourceDomainFuncKnown(f){return false,false}
    o:=f.sourceDomainFunc;return o.interpretation.IsEmpty(),true
}
func ScopedSourceBuiltinDomainAxiomKnown(a DomainAxiom)bool{return sourceMixedDomainAxiomKnown(a)}
func ScopedSourceBuiltinDomainFunctionsEach(d *Domain,f func(*DomainFunc)bool)bool{
    if f==nil{return false}
    actual,_,k:=scopedSourceDomainFields(d);if !k{return false}
    if actual.Functions.list.Known(){
        // Original List.foreach field order; technical rejection
        // stops unqualified callback, no later callback demand.
        rest:=actual.Functions.list
        for !rest.IsEmpty(){v:=sourcewriterlist.Head(rest);if !scopedSourceDomainFuncKnown(v)||!f(v){return false};rest=sourcewriterlist.DropOne(rest)};return true
    }
    // Actual fitting Vector.foreach prefix1 in order (larger held).
    if actual.Functions.vector.Len()>32{return false}
    for i:=0;i<actual.Functions.vector.Len();i++{v:=actual.Functions.vector.At(i);if !scopedSourceDomainFuncKnown(v)||!f(v){return false}}
    return true
}
func ScopedSourceBuiltinDomainAxiomsEach(d *Domain,f func(DomainAxiom)bool)bool{
    if f==nil{return false}
    actual,_,k:=scopedSourceDomainFields(d);if !k{return false}
    if actual.Axioms.list.Known(){
        rest:=actual.Axioms.list
        for !rest.IsEmpty(){v:=sourcewriterlist.Head(rest);if !sourceMixedDomainAxiomKnown(v)||!f(v){return false};rest=sourcewriterlist.DropOne(rest)};return true
    }
    if actual.Axioms.vector.Len()>32{return false}
    for i:=0;i<actual.Axioms.vector.Len();i++{v:=actual.Axioms.vector.At(i);if !sourceMixedDomainAxiomKnown(v)||!f(v){return false}}
    return true
}
