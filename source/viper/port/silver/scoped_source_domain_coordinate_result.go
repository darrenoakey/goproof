// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.findNecessaryTypeInstances selected full
// source phase, including final done.map(_.t).toSet.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceDomainCoordinateResult(w *sourceDomainCoordinateWorklist)(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if w==nil||w.self!=w||!w.done.Known(){return no,false}
    // Original mutable.HashSet strict map: actual factory newBuilder
    // with default table, then fresh iterator even if done is empty.
    // Complete mutable HashSet result before separate immutable toSet.
    mapped,k:=scalachamp.NewSourceDistinctSet(w.typeOps);if !k{return no,false}
    it,k:=scalachamp.NewSourceMutableSetIterator(w.done);if !k{return no,false}
    for{
        more,k:=it.HasNext();if !k{return no,false};if !more{break}
        tc,k:=it.Next();if !k||!sourceDomainCoordinateKnown(tc){return no,false}
        t:=tc.T();_,k=mapped.Add(t);if !k{return no,false}
    }
    // Original mutable HashSet.toSet => immutable Set.from. Empty
    // knownSize shortcut; otherwise fresh immutable SetBuilder then
    // actual mutable HashSet iterator and addOne.
    if mapped.Len()==0{return scalachamp.Empty(w.typeOps,scalachamp.SetFactory)}
    builder,k:=scalachamp.NewBuilder(w.typeOps,scalachamp.SetFactory);if !k{return no,false}
    values,k:=scalachamp.NewSourceMutableSetIterator(mapped);if !k{return no,false}
    for{more,k:=values.HasNext();if !k{return no,false};if !more{break};t,k:=values.Next();if !k||!builder.Add(t){return no,false}}
    return builder.Result(),true
}
func sourceDomainFindNecessaryTypeInstances(p *Program,threshold int32,defaultType func()(Type,bool),ctor *sourceDomainCoordinateWitness)(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if defaultType==nil||!ctor.known(){return no,false}
    // Original domainFunctionAxiomMap and independent direct
    // ground-type traversal, GTIs, allDirectGroundTypes, coordinate
    // worklist initialization, while, then final result.
    direct,k:=sourceDomainGroundDirectStart(p);if !k{return no,false}
    all,k:=sourceDomainAllDirectGroundTypes(direct,defaultType);if !k{return no,false}
    work,k:=sourceDomainCoordinateWorklistStart(p,all,direct.typeOps,ctor);if !k{return no,false}
    if !sourceDomainCoordinateLoop(work,ctor,defaultType,threshold){return no,false}
    return sourceDomainCoordinateResult(work)
}
