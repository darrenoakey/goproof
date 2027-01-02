// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Technical authority for actual original immutable ordered sets.
// No source module, callback or collection allocation inferred.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/silver")
type sourceBuiltinKeyAuthority struct{
    self *sourceBuiltinKeyAuthority
    terms *sourceTermKeyEffects
    sorts *scalachamp.Ops[Sort]
    functions *scalachamp.Ops[*DomainFun]
    functionDecls *scalachamp.Ops[*FunctionDecl]
    axioms *scalachamp.Ops[Term]
    ground *scalachamp.Ops[silver.GenericType]
    types *scalachamp.Ops[*silver.DomainType]
    instances *scalachamp.Ops[*sourceBuiltinInstancePair]
}
func sourceBuiltinNewKeyAuthority(terms *sourceTermKeyEffects)(*sourceBuiltinKeyAuthority,bool){
    if !terms.known(){return nil,false}
    sort,k:=scalachamp.NewOps(sourceSortHash,sourceSortEqual,func(a,b Sort)(bool,bool){return a==b,sourceSortKnown(a)&&sourceSortKnown(b)});if !k{return nil,false}
    funcs,k:=sourceBuiltinDomainFunOps(terms.domainFunctions);if !k{return nil,false}
    functionDecls,k:=sourceFunctionDeclKeyOps(terms);if !k{return nil,false}
    axioms,k:=sourceBuiltinAxiomTermOps(terms);if !k{return nil,false}
    ground,k:=scalachamp.NewOps(func(x silver.GenericType)(uint32,bool){if !silver.ScopedSourceBuiltinTypeKnown(x){return 0,false};return silver.SourceTypeHash(x)},func(a,b silver.GenericType)(bool,bool){if !silver.ScopedSourceBuiltinTypeKnown(a)||!silver.ScopedSourceBuiltinTypeKnown(b){return false,false};return silver.SourceTypeEqual(a,b)},func(a,b silver.GenericType)(bool,bool){return a==b,silver.ScopedSourceBuiltinTypeKnown(a)&&silver.ScopedSourceBuiltinTypeKnown(b)});if !k{return nil,false}
    types,k:=scalachamp.NewOps(func(x *silver.DomainType)(uint32,bool){if !silver.ScopedSourceBuiltinTypeKnown(x){return 0,false};return silver.SourceTypeHash(x)},func(a,b *silver.DomainType)(bool,bool){if !silver.ScopedSourceBuiltinTypeKnown(a)||!silver.ScopedSourceBuiltinTypeKnown(b){return false,false};return silver.SourceTypeEqual(a,b)},func(a,b *silver.DomainType)(bool,bool){return a==b,silver.ScopedSourceBuiltinTypeKnown(a)&&silver.ScopedSourceBuiltinTypeKnown(b)});if !k{return nil,false}
    instances,k:=sourceBuiltinInstancePairOps();if !k{return nil,false}
    x:=&sourceBuiltinKeyAuthority{terms:terms,sorts:sort,functions:funcs,functionDecls:functionDecls,axioms:axioms,ground:ground,types:types,instances:instances};x.self=x;return x,true
}
func(x *sourceBuiltinKeyAuthority)known()bool{return x!=nil&&x.self==x&&x.terms.known()&&x.sorts!=nil&&x.functions!=nil&&x.functionDecls!=nil&&x.axioms!=nil&&x.ground!=nil&&x.types!=nil&&x.instances!=nil}
func sourceBuiltinInstallKeyLaw[A any](w *sourceBuiltinOrderedWitness[A],ops *scalachamp.Ops[A],known func(A)bool)bool{
    if w==nil||w.self!=w||ops==nil||known==nil||w.keys!=nil||w.keyKnown!=nil||w.mapOwner!=nil||w.mapIdentity!=nil||w.setOwner!=nil{return false}
    w.keys,w.keyKnown=ops,known;return w.known()
}
func(x *sourceBuiltinKeyAuthority)bindNew(w *sourceBuiltinNewEffects)bool{
    if !x.known()||w==nil||w.self!=w{return false}
    return sourceBuiltinInstallKeyLaw(w.sorts,x.sorts,sourceSortKnown)&&sourceBuiltinInstallKeyLaw(w.functions,x.functions,sourceDomainFunKeyKnown)&&sourceBuiltinInstallKeyLaw(w.axioms,x.axioms,sourceBuiltinAxiomTermKeyKnown)
}
func(x *sourceBuiltinKeyAuthority)bindAnalyze(w *sourceBuiltinAnalyzeEffects)bool{
    if !x.known()||w==nil||w.self!=w{return false}
    return sourceBuiltinInstallKeyLaw(w.groundTypes,x.ground,func(t silver.GenericType)bool{return silver.ScopedSourceBuiltinTypeKnown(t)})&&sourceBuiltinInstallKeyLaw(w.domainTypes,x.types,func(t *silver.DomainType)bool{return silver.ScopedSourceBuiltinTypeKnown(t)})&&sourceBuiltinInstallKeyLaw(w.instances,x.instances,sourceBuiltinInstancePairKnown)
}
func(x *sourceBuiltinKeyAuthority)matches(v BuiltinDomainsContributor,w *sourceBuiltinAnalyzeEffects)bool{
    if !x.known()||!sourceBuiltinConcreteKnown(v)||!w.known(){return false}
    o:=sourceBuiltinDomainBase(v).sourceBuiltin
    return o.sortWitness.keys==x.sorts&&o.functionWitness.keys==x.functions&&o.axiomWitness.keys==x.axioms&&w.groundTypes.keys==x.ground&&w.domainTypes.keys==x.types&&w.instances.keys==x.instances
}
