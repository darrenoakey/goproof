// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultDomainsContributor actual eager constructor/lifetime.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
type sourceUserDomainNewEffects struct{
    self *sourceUserDomainNewEffects
    class func()bool
    keys *sourceBuiltinKeyAuthority
    sortFactory *sourceSymbolSortFactory
    sorts *sourceBuiltinOrderedWitness[Sort]
    functions *sourceBuiltinOrderedWitness[*DomainFun]
    axioms *sourceBuiltinOrderedWitness[*sourceUserDomainAxiomPair]
    axiomOps *scalachamp.Ops[*sourceUserDomainAxiomPair]
    unique *sourceUserDomainUniqueEffects
}
func(w *sourceUserDomainNewEffects)known(c *DefaultSymbolConverterImpl)bool{
    return w!=nil&&w.self==w&&w.class!=nil&&w.keys.known()&&w.sortFactory.known(c)&&w.sorts.known()&&w.functions.known()&&w.axioms.known()&&w.axiomOps!=nil&&w.sorts.keys==w.keys.sorts&&w.functions.keys==w.keys.functions&&w.axioms.keys==w.axiomOps&&w.unique.known()&&w.unique.keys==w.keys
}
func sourceUserDomainBindKeys(w *sourceUserDomainNewEffects)bool{
    if w==nil||w.self!=w||!w.keys.known()||w.axiomOps!=nil{return false}
    axioms,k:=sourceUserDomainAxiomPairOps(w.keys.terms);if !k{return false}
    if !sourceBuiltinInstallKeyLaw(w.sorts,w.keys.sorts,sourceSortKnown)||!sourceBuiltinInstallKeyLaw(w.functions,w.keys.functions,sourceDomainFunKeyKnown)||!sourceBuiltinInstallKeyLaw(w.axioms,axioms,sourceUserDomainAxiomPairKnown){return false}
    w.axiomOps=axioms;return true
}
type sourceUserDomainOwner struct{
    self *DefaultDomainsContributor
    converter *DefaultSymbolConverterImpl
    translator *DefaultDomainsTranslator
    effects *sourceUserDomainNewEffects
    sorts *sourceBuiltinOrderedSet[Sort]
    functions *sourceBuiltinOrderedSet[*DomainFun]
    axioms *sourceBuiltinOrderedSet[*sourceUserDomainAxiomPair]
    unique *sourceUserDomainUniqueMap
}
func sourceUserDomainKnown(x *DefaultDomainsContributor)bool{
    if x==nil||x.Self()!=x||x.sourceUserDomain==nil{return false};o:=x.sourceUserDomain
    return o.self==x&&o.converter==x.symbolConverter&&o.translator==x.domainTranslator&&sourceDomainsTranslatorKnown(o.translator)&&o.effects.known(o.converter)&&o.sorts.known()&&o.functions.known()&&o.axioms.known()&&sourceUserDomainUniqueMapKnown(o.unique,o.effects.unique)&&x.collectedSorts==nil&&x.collectedFunctions==nil&&x.collectedAxioms==nil&&x.uniqueSymbols==nil
}
type sourceUserDomainNewToken struct{self *sourceUserDomainNewToken;effects *sourceUserDomainNewEffects;used bool}
func sourceUserDomainNewDemand(w *sourceUserDomainNewEffects)(*sourceUserDomainNewToken,bool){
    if w==nil||w.self!=w||w.class==nil||!w.class(){return nil,false}
    t:=&sourceUserDomainNewToken{effects:w};t.self=t;return t,true
}
func sourceUserDomainConstruct(t *sourceUserDomainNewToken,c *DefaultSymbolConverterImpl,d *DefaultDomainsTranslator)(*DefaultDomainsContributor,bool){
    if t==nil||t.self!=t||t.used||!t.effects.known(c)||!sourceDomainsTranslatorKnown(d){return nil,false};t.used=true
    w:=t.effects;x:=&DefaultDomainsContributor{symbolConverter:c,domainTranslator:d};x.InitSelf(x)
    // Original three independent actual InsertionOrderedSet.apply()
    // followed by nested MultiMap.empty, in original field order.
    sorts,k:=sourceBuiltinOrderedEmpty(w.sorts);if !k{return nil,false}
    functions,k:=sourceBuiltinOrderedEmpty(w.functions);if !k{return nil,false}
    axioms,k:=sourceBuiltinOrderedEmpty(w.axioms);if !k{return nil,false}
    unique,k:=sourceUserDomainUniqueEmpty(w.unique);if !k{return nil,false}
    x.sourceUserDomain=&sourceUserDomainOwner{self:x,converter:c,translator:d,effects:w,sorts:sorts,functions:functions,axioms:axioms,unique:unique}
    return x,sourceUserDomainKnown(x)
}
func sourceUserDomainReset(x *DefaultDomainsContributor)bool{
    if !sourceUserDomainKnown(x){return false};o:=x.sourceUserDomain;w:=o.effects
    sorts,k:=sourceBuiltinOrderedEmpty(w.sorts);if !k{return false};o.sorts=sorts
    functions,k:=sourceBuiltinOrderedEmpty(w.functions);if !k{return false};o.functions=functions
    axioms,k:=sourceBuiltinOrderedEmpty(w.axioms);if !k{return false};o.axioms=axioms
    unique,k:=sourceUserDomainUniqueEmpty(w.unique);if !k{return false};o.unique=unique
    return true
}
func(x *DefaultDomainsContributor)requireOrdinaryUserDomain(){if x.sourceUserDomain!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultDomainsContributor native entry held"})}}
