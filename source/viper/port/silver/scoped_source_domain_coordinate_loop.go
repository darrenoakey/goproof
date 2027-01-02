// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.scala240–290 coordinate worklist.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
func sourceDomainWorklistCollectTypes(w *sourceDomainCoordinateWorklist,tc GenericInstanceTypeCoordinate,defaultType func()(Type,bool))(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if !sourceDomainCoordinateKnown(tc){return no,false}
    switch x:=tc.(type){
    case *DomainInstanceTypeCoordinate:
        d:=x.dt
        // Original getOrElseUpdate name first, retained actual
        // collectTypes on miss only, separate repeated dt.domainName.
        return w.domainTypes.GetOrElseUpdate(d.DomainName(),func()(scalachamp.Set[Type],bool){
            domain,k:=sourceDomainGroundFindDomain(w.program,x.dt.DomainName());if !k{return no,false}
            return sourceDomainCollectTypes(domain,w.program,w.typeOps,defaultType,make(map[Node]bool))
        })
    case *CollectionTypeCoordinate,*MapTypeCoordinate:return scalachamp.Empty(w.typeOps,scalachamp.SetFactory)
    default:return no,false
    }
}
func sourceDomainWorklistArgsDone(w *sourceDomainCoordinateWorklist,args SourceDomainSeq[TypeCoordinate])bool{
    if !args.known(){return false}
    contains:=func(tc TypeCoordinate)bool{yes,k:=w.done.Contains(tc);return k&&yes}
    // Original concrete List.forall direct loop; fitting Vector uses
    // inherited iterator forall, short-circuit each predicate.
    if args.list.Known(){return sourcewriterlist.Forall(args.list,contains)}
    it,k:=sourceOpenDomainSeqIterator(args);if !k{return false}
    for{more,k:=it.hasNext();if !k{return false};if !more{return true};tc,k:=it.next();if !k||!contains(tc){return false}}
}
func sourceDomainCoordinateLoop(w *sourceDomainCoordinateWorklist,ctor *sourceDomainCoordinateWitness,defaultType func()(Type,bool),threshold int32)bool{
    if w==nil||w.self!=w||!w.todo.known()||!w.done.Known()||!ctor.known()||defaultType==nil{return false}
    for w.todo.length()!=0{
        // Original dequeue(removeHead), independent asserts in order.
        tc,k:=w.todo.removeHead();if !k||!sourceDomainCoordinateKnown(tc){return false}
        present,k:=w.done.Contains(tc);if !k||!present{return false}
        present,k=w.luggage.Contains(tc);if !k||!present{return false}
        ntcs,k:=scalachamp.NewSourceDistinctSet(w.coordinateOps);if !k{return false}
        switch x:=tc.(type){
        case *AtomicTypeCoordinate:
            // Actual empty branch.
        case GenericInstanceTypeCoordinate:
            o:=sourceDomainCoordinateBase(x).sourceCoordinate
            if !sourceDomainWorklistArgsDone(w,o.args){return false}
            types,k:=sourceDomainWorklistCollectTypes(w,x,defaultType);if !k{return false}
            if !types.Each(func(t Type)bool{
                // Original independently each type.substitute using
                // gitc.typeSubstitution then actual fresh coordinate.
                sub,k:=sourceDomainCoordinateTypeSubstitution(x);if !k{return false}
                actual,k:=sourceScopedTypeSubstitute(t,sub);if !k{return false}
                tc2,k:=sourceDomainMakeTypeCoordinate(actual,ctor);if !k{return false}
                present,k:=w.done.Contains(tc2);if !k{return false};if present{return true}
                inflation,k:=sourceDomainInflationMap(w,tc,t);if !k{return false}
                return sourceDomainLuggageRetain(w,tc2,inflation,threshold,ntcs)
            }){return false}
        default:return false
        }
        // Actual ntcs.foreach, independent subTCs then forall with
        // fresh done.union(ntcs) on *each* child before contains.
        if !ntcs.ForEach(func(ntc TypeCoordinate)bool{
            children,k:=sourceDomainCoordinateSubTCs(ntc,w.coordinateOps);if !k{return false}
            check:=func(child TypeCoordinate)bool{
                merged,k:=scalachamp.SourceMutableSetUnion(w.done,ntcs);if !k{return false}
                yes,k:=merged.Contains(child);return k&&yes
            }
            // Original compact Set1–4 forall direct short circuit;
            // HashSet inherits actual IterableOnce iterator forall.
            if children.Factory()==scalachamp.SetFactory{
                if !children.Each(check){return false}
            }else{
                it,k:=scalachamp.NewSourceSetIterator(children);if !k{return false}
                for{more,k:=it.HasNext();if !k{return false};if !more{break};child,k:=it.Next();if !k||!check(child){return false}}
            }
            return sourceDomainRecursiveEnqueue(w,ntc)
        }){return false}
    }
    return true
}
