// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original Silicon BuiltinDomainsContributor.analyze selected
// sourceDomain.typVars.zip(builtinTypeInstance.typeArguments).toMap.
package silver
import "gobra-direct/viper/deps/scalachamp"
func ScopedSourceBuiltinDomainType(sourceDomain *Domain,builtin GenericType)(*DomainType,bool){
    if !sourceDomainGroundTypeKnown(builtin){return nil,false}
    // Original left typVars getter before independent builtin typeArguments.
    f,_,k:=scopedSourceDomainFields(sourceDomain);if !k{return nil,false}
    args,k:=sourceChopperUsageTypeArguments(builtin);if !k{return nil,false}
    pairs,k:=sourceDomainStrictZip(f.TypVars,args,func(tv *TypeVar,t Type)*ScopedSourceTypeBinding{return NewScopedSourceTypeBinding(tv,t)});if !k{return nil,false}
    var m scalachamp.Map[*TypeVar,Type]
    if sourceTerminationSeqKnownSize(pairs)==0{
        m,k=scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return nil,false}
    }else{
        b,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return nil,false}
        it,k:=sourceOpenDomainSeqIterator(pairs);if !k{return nil,false}
        for{more,k:=it.hasNext();if !k{return nil,false};if !more{break};p,k:=it.next();if !k||!p.known()||!b.Add(p.key,p.value){return nil,false}}
        m=b.Result()
    }
    types,k:=sourceDomainTypeMapNResult(m);if !k{return nil,false}
    // Actual DomainType(sourceDomain,instantiation) companion
    // independently re-demands name and typVars.
    return sourceDomainGroundCompanionType(sourceDomain,sourceDomainGroundAppMap{many:types})
}
