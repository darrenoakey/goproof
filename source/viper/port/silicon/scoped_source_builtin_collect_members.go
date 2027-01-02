// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainsContributor.collectFunctions/collectAxioms.
package silicon
import "gobra-direct/viper/silver"
func sourceBuiltinCollectFunctions(x BuiltinDomainsContributor,domains *sourceBuiltinOrderedSet[*sourceBuiltinInstancePair],program *silver.Program,converter *sourceBuiltinAwareEffects,w *sourceBuiltinDomainFunctionEffects)bool{
    if !sourceBuiltinConcreteKnown(x)||!domains.known()||!converter.known()||!w.known(){return false}
    return domains.foreach(func(d *sourceBuiltinInstancePair)bool{
        if !sourceBuiltinInstancePairKnown(d){return false}
        return silver.ScopedSourceBuiltinDomainFunctionsEach(d.domain,func(df *silver.DomainFunc)bool{
            empty,k:=silver.ScopedSourceBuiltinDomainFuncInterpretationEmpty(df);if !k{return false};if !empty{return true}
            // Original += reads collectedFunctions receiver before
            // actual RHS converter and source toFunction.
            o:=sourceBuiltinDomainBase(x).sourceBuiltin;old:=o.functions
            c,k:=sourceBuiltinSymbolConverter(x,converter);if !k{return false}
            actual,k:=sourceBuiltinDomainFunction(c,df,program,w);if !k{return false}
            function,k:=actual.(*DomainFun);if !k{return false}
            next,k:=old.incl(function);if !k{return false};o.functions=next;return true
        })
    })
}
func sourceBuiltinCollectAxioms(x BuiltinDomainsContributor,domains *sourceBuiltinOrderedSet[*sourceBuiltinInstancePair],converter *sourceBuiltinAwareEffects,w *sourceBuiltinAxiomTransformEffects)bool{
    if !sourceBuiltinConcreteKnown(x)||!domains.known()||!converter.known()||!w.known(){return false}
    return domains.foreach(func(d *sourceBuiltinInstancePair)bool{
        if !sourceBuiltinInstancePairKnown(d){return false}
        return silver.ScopedSourceBuiltinDomainAxiomsEach(d.domain,func(ax silver.DomainAxiom)bool{
            o:=sourceBuiltinDomainBase(x).sourceBuiltin;old:=o.axioms
            term,k:=sourceBuiltinTranslateAxiom(x,ax,d.typ,converter,func(t Term,name string)(Term,bool){return sourceBuiltinAxiomTransform(t,name,w)});if !k{return false}
            next,k:=old.incl(term);if !k{return false};o.axioms=next;return true
        })
    })
}
