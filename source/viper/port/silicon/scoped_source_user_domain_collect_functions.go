// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultDomainsContributor collectDomainSorts and
// collectDomainMembers selected function region.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
func sourceUserDomainCollectSorts(x *DefaultDomainsContributor,types scalachamp.Set[*silver.DomainType])bool{
    if !sourceUserDomainKnown(x)||!types.Valid(){return false}
    // Original HashSet inherits IterableOnceOps.forall using its
    // actual iterator; compact Set1–4 override direct field forall.
    if types.Factory()==scalachamp.HashSetFactory{
        it,k:=scalachamp.NewSourceSetIterator(types);if !k{return false}
        for{more,k:=it.HasNext();if !k{return false};if !more{break}
            d,k:=it.Next();if !k{return false};yes,k:=silver.ScopedSourceBuiltinDomainConcrete(d);if !k||!yes{return false}
        }
    }else if !types.Each(func(d *silver.DomainType)bool{yes,k:=silver.ScopedSourceBuiltinDomainConcrete(d);return k&&yes}){return false}
    return types.Each(func(d *silver.DomainType)bool{
        o:=x.sourceUserDomain
        sort,k:=sourceSymbolConverterToSort(o.converter,d,o.effects.sortFactory);if !k{return false}
        // Original val domainSort then independent collectedSorts +=.
        next,k:=o.sorts.incl(sort);if !k{return false};o.sorts=next;return true
    })
}
func sourceUserDomainCollectFunctions(x *DefaultDomainsContributor,domain *silver.Domain,p *silver.Program,w *sourceBuiltinDomainFunctionEffects)bool{
    if !sourceUserDomainKnown(x)||!silver.ScopedSourceBuiltinDomainKnown(domain)||!w.known()||w.factories!=x.sourceUserDomain.effects.keys.terms.factories{return false}
    o:=x.sourceUserDomain
    return silver.ScopedSourceBuiltinDomainFunctionsEach(domain,func(f *silver.DomainFunc)bool{
        empty,k:=silver.ScopedSourceBuiltinDomainFuncInterpretationEmpty(f);if !k{return false};if !empty{return true}
        converted,k:=sourceDefaultDomainFunction(o.converter,f,p,o.effects.sortFactory,w);if !k{return false}
        function,k:=converted.(*DomainFun);if !k{return false}
        // Original fct val then independent collection assignment.
        next,k:=o.functions.incl(function);if !k{return false};o.functions=next
        unique,emptyArgs,k:=silver.ScopedSourceUserDomainUniqueFields(f);if !k{return false};if !unique{return true}
        if !emptyArgs{return false} // original assertion error held
        old:=o.unique
        // Original uniqueSymbols.addBinding(fct.resultSort, fct),
        // retained exact source getter and same concrete value.
        result:=function.ResultSort();if !sourceSortKnown(result){return false}
        updated,k:=sourceUserDomainUniqueAdd(old,result,function,o.effects.unique);if !k{return false};o.unique=updated;return true
    })
}
