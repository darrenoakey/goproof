// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.findNecessaryTypeInstances178–211 gtis.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
func sourceDomainGroundLookupAppArgument(app *DomainFuncApp,tv *TypeVar)(Type,bool){
    // Original app.typVarMap.get(tv).get: actual retained map and
    // fresh successful Some before get; missing exception held.
    m,k:=sourceDomainGroundAppMapOf(app);if !k{return nil,false}
    lower,k:=m.values();if !k{return nil,false}
    v,found,k:=lower.Get(tv);if !k||!found{return nil,false}
    return sourceoption.Some(v).Get(),true
}
func sourceDomainGTIForAxiom(o *sourceDomainGroundDirectPhase,dfa *DomainFuncApp,pair *sourceDomainFunctionAxiomPair,defaultType func()(Type,bool))(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if pair==nil||!sourcePureFunctionNodeOwned(pair.application)||!sourcePureFunctionNodeOwned(pair.axiom){return no,false}
    // Original independent called domain lookup and type parameters,
    // then axiom domain lookup and its independent type parameters.
    d2,k:=sourceDomainGroundFindDomain(o.program,dfa.DomainName());if !k{return no,false}
    fields,_,k:=scopedSourceDomainFields(d2);if !k{return no,false};tvs:=fields.TypVars
    axDom,k:=sourceDomainGroundFindDomain(o.program,pair.axiom.DomainName());if !k{return no,false}
    axFields,_,k:=scopedSourceDomainFields(axDom);if !k{return no,false};axTvs:=axFields.TypVars
    // Original complete first tvs.map of pair._1 typVarMap, then
    // independent second complete tvs.map of dfa typVarMap.
    left,k:=sourceLibrarySeqMap(tvs,func(tv *TypeVar)(Type,bool){return sourceDomainGroundLookupAppArgument(pair.application,tv)});if !k{return no,false}
    right,k:=sourceLibrarySeqMap(tvs,func(tv *TypeVar)(Type,bool){return sourceDomainGroundLookupAppArgument(dfa,tv)});if !k{return no,false}
    subst,k:=sourceDomainUnifyWithDefault(axTvs,left,right,defaultType);if !k{return no,false}
    if subst.IsEmpty(){return scalachamp.Empty(o.typeOps,scalachamp.SetFactory)}
    name:=pair.axiom.DomainName()
    // Actual constructor receives retained original complete map,
    // technical MapN projection does not create a new source map.
    actual,k:=sourceDomainTypeMapNResult(subst.Get());if !k{return no,false}
    var t *DomainType
    if axTvs.list.Known(){t,k=sourceNewListDomainType(name,actual,axTvs.list)}else{t,k=NewScopedSourceVectorDomainType(name,actual,axTvs.vector)}
    if !k{return no,false}
    builder,k:=scalachamp.NewBuilder(o.typeOps,scalachamp.SetFactory);if !k||!builder.Add(t){return no,false};return builder.Result(),true
}
func sourceDomainGTIs(o *sourceDomainGroundDirectPhase,defaultType func()(Type,bool))(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if o==nil||o.self!=o||!o.axiomMap.Valid()||!o.allGroundDFAs.known()||o.typeOps==nil||defaultType==nil{return no,false}
    // Original ArrayBuffer.flatMap of actual DFA names, successful
    // group map lookup Some then complete source List.flatMap.
    instantiated,k:=sourceResolverBufferFlatMapSet(o.allGroundDFAs,func(dfa *DomainFuncApp)(scalachamp.Set[Type],bool){
        name:=dfa.Funcname();ps,found,k:=o.axiomMap.Get(name);if !k{return no,false}
        if !found{return scalachamp.Empty(o.typeOps,scalachamp.SetFactory)}
        selected:=sourceoption.Some(ps)
        all,k:=sourcewriterlist.FlatMapSetIteratorQualified(selected.Get(),func(pair *sourceDomainFunctionAxiomPair)(scalachamp.Set[Type],bool){return sourceDomainGTIForAxiom(o,dfa,pair,defaultType)});if !k{return no,false}
        // Original complete List.flatMap then separate .toSet.
        if all.IsEmpty(){return scalachamp.Empty(o.typeOps,scalachamp.SetFactory)}
        b,k:=scalachamp.NewBuilder(o.typeOps,scalachamp.SetFactory);if !k{return no,false}
        it,k:=sourcewriterlist.NewSourceListIterator(all);if !k{return no,false}
        for{more,k:=it.HasNext();if !k{return no,false};if !more{break};v,k:=it.Next();if !k||!b.Add(v){return no,false}}
        return b.Result(),true
    });if !k{return no,false}
    // Original independent second ArrayBuffer.flatMap(downClosureGround)
    // then actual .toSet, before direct builder result is demanded.
    closed,k:=sourceResolverBufferFlatMapSet(instantiated,func(t Type)(scalachamp.Set[Type],bool){return sourceDomainDownClosureGround(t,o.typeOps)});if !k{return no,false}
    return sourceResolverBufferToSet(closed,o.typeOps)
}
func sourceDomainAllDirectGroundTypes(o *sourceDomainGroundDirectPhase,defaultType func()(Type,bool))(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    gtis,k:=sourceDomainGTIs(o,defaultType);if !k||o.directGroundTypes==nil{return no,false}
    direct:=o.directGroundTypes.Result()
    all,_,k:=scalachamp.Concat(direct,gtis);return all,k
}
