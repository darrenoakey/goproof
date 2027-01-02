// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainsContributor.collectSorts actual source.
package silicon
import "gobra-direct/viper/silver"
func sourceBuiltinCollectSorts(x BuiltinDomainsContributor,types *sourceBuiltinOrderedSet[*silver.DomainType],w *sourceBuiltinAwareEffects)bool{
    if !sourceBuiltinConcreteKnown(x)||!types.known()||!w.known(){return false}
    // Original concrete assertion before independent ordered foreach.
    concrete,k:=types.forall(silver.ScopedSourceBuiltinDomainConcrete);if !k||!concrete{return false}
    return types.foreach(func(t *silver.DomainType)bool{
        converter,k:=sourceBuiltinSymbolConverter(x,w);if !k{return false}
        sort,k:=sourceBuiltinAwareToSort(converter,t);if !k{return false}
        // Original var += desugars receiver current collectedSorts,
        // actual incl, then assignment of retained result.
        o:=sourceBuiltinDomainBase(x).sourceBuiltin
        next,k:=o.sorts.incl(sort);if !k{return false};o.sorts=next;return true
    })
}
