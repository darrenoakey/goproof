// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances 211–235 coordinate worklist initialization.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")
type sourceDomainLuggageMap=scalachamp.Map[*TypeVar,int32]
type sourceDomainLuggagePair struct{key *TypeVar;depth int32}
type sourceDomainCoordinateWorklist struct{
    self *sourceDomainCoordinateWorklist
    program *Program
    typeOps *scalachamp.Ops[Type]
    coordinateOps *scalachamp.Ops[TypeCoordinate]
    luggageOps *scalachamp.MapOps[*TypeVar,int32]
    domainTypes *scalachamp.SourceMutableLookupMap[string,scalachamp.Set[Type]]
    todo *sourceParserDeque[TypeCoordinate]
    done *scalachamp.SourceDistinctSet[TypeCoordinate]
    luggage *scalachamp.SourceMutableLookupMap[TypeCoordinate,sourceDomainLuggageMap]
}
func sourceDomainQueueContains(q *sourceParserDeque[TypeCoordinate],value TypeCoordinate)(bool,bool){
    if !q.known()||!sourceDomainCoordinateKnown(value){return false,false}
    // Original Queue.contains = SeqOps.exists(_ == elem), actual
    // mutable.IndexedSeq view iterator captures length before first
    // hasNext. Each next uses current index then increments/decrements.
    current,remainder:=0,q.length()
    for remainder>0{
        if !q.known()||current>=q.length(){return false,false}
        item:=q.at(current);current++;remainder--
        same,k:=sourceDomainCoordinateEqual(item,value);if !k||same{return same,k}
    }
    return false,true
}
func sourceDomainRecursiveEnqueue(w *sourceDomainCoordinateWorklist,tc TypeCoordinate)bool{
    if w==nil||w.self!=w||!sourceDomainCoordinateKnown(tc){return false}
    fresh,k:=w.done.Add(tc);if !k{return false};if !fresh{return true}
    // Original independent contains assertions before/after all
    // recursive bottom-up children, actual foreach receiver.
    in,k:=sourceDomainQueueContains(w.todo,tc);if !k||in{return false}
    children,k:=sourceDomainCoordinateSubTCs(tc,w.coordinateOps);if !k{return false}
    if !children.Each(func(child TypeCoordinate)bool{
        in,k:=sourceDomainQueueContains(w.todo,child);return k&&(in||sourceDomainRecursiveEnqueue(w,child))
    }){return false}
    in,k=sourceDomainQueueContains(w.todo,tc);if !k||in{return false}
    return w.todo.append(tc)
}
func sourceDomainInitialLuggage(t Type,ops *scalachamp.MapOps[*TypeVar,int32])(sourceDomainLuggageMap,bool){
    var no sourceDomainLuggageMap
    if d,k:=t.(*DomainType);k{
        params,k:=sourceDomainCoordinateTypeParams(d);if !k{return no,false}
        pairs,k:=sourceLibrarySeqMap(params,func(tv *TypeVar)(*sourceDomainLuggagePair,bool){if !sourceDomainTypeKeyKnown(tv){return nil,false};return &sourceDomainLuggagePair{tv,0},true});if !k{return no,false}
        if sourceTerminationSeqKnownSize(pairs)==0{return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)}
        b,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
        it,k:=sourceOpenDomainSeqIterator(pairs);if !k{return no,false}
        for{more,k:=it.hasNext();if !k{return no,false};if !more{break};pair,k:=it.next();if !k||pair==nil||!b.Add(pair.key,pair.depth){return no,false}}
        return b.Result(),true
    }
    return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
}
func sourceDomainCoordinateWorklistStart(p *Program,allDirect scalachamp.Set[Type],typeOps *scalachamp.Ops[Type],ctor *sourceDomainCoordinateWitness)(*sourceDomainCoordinateWorklist,bool){
    if _,k:=ScopedSourceProgramFieldsOf(p);!k||!allDirect.Valid()||typeOps==nil||!ctor.known(){return nil,false}
    // Original allocation order: mutable.HashMap.empty domainTypes,
    // new Queue, new mutable.HashSet done, new mutable.HashMap luggage.
    names,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false});if !k{return nil,false}
    domains,k:=scalachamp.NewSourceMutableLookupMap[string,scalachamp.Set[Type]](names);if !k{return nil,false}
    todo:=sourceNewParserDeque[TypeCoordinate]()
    coordOps,k:=sourceDomainCoordinateOps();if !k{return nil,false}
    done,k:=scalachamp.NewSourceDistinctSet(coordOps);if !k{return nil,false}
    luggage,k:=scalachamp.NewSourceMutableLookupMap[TypeCoordinate,sourceDomainLuggageMap](coordOps);if !k{return nil,false}
    tvKeys,k:=sourceDomainTypeKeyOps();if !k{return nil,false}
    luggageOps,k:=scalachamp.NewMapOps(tvKeys,func(a,b int32)(bool,bool){return a==b,true});if !k{return nil,false}
    w:=&sourceDomainCoordinateWorklist{program:p,typeOps:typeOps,coordinateOps:coordOps,luggageOps:luggageOps,domainTypes:domains,todo:todo,done:done,luggage:luggage};w.self=w
    // Original allDirectGroundTypes foreach, actual coordinate then
    // recursive enqueue, independent luggage presence and original
    // conditional map update (only current root's luggage).
    if !allDirect.Each(func(t Type)bool{
        tc,k:=sourceDomainMakeTypeCoordinate(t,ctor);if !k||!sourceDomainRecursiveEnqueue(w,tc){return false}
        present,k:=w.luggage.Contains(tc);if !k{return false};if present{return true}
        m,k:=sourceDomainInitialLuggage(t,luggageOps);return k&&w.luggage.AddOne(tc,m)
    }){return nil,false}
    return w,true
}
