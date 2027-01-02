// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.scala274–284 coordinate luggage update.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceDomainLuggageWithin(m sourceDomainLuggageMap,threshold int32)(bool,bool){
    if !m.Valid(){return false,false}
    // Original fresh values view and actual direct values iterator;
    // forall short circuits on first excessive signed depth.
    it,k:=scalachamp.NewSourceMapValueIterator(m);if !k{return false,false}
    for{more,k:=it.HasNext();if !k{return false,false};if !more{return true,true};depth,k:=it.Next();if !k{return false,false};if depth>threshold{return false,true}}
}
func sourceDomainLuggageRetain(w *sourceDomainCoordinateWorklist,tc2 TypeCoordinate,inflation sourceDomainLuggageMap,threshold int32,ntcs *scalachamp.SourceDistinctSet[TypeCoordinate])bool{
    if w==nil||w.self!=w||!sourceDomainCoordinateKnown(tc2)||!inflation.Valid()||!ntcs.Known(){return false}
    within,k:=sourceDomainLuggageWithin(inflation,threshold);if !k{return false};if !within{return true}
    present,k:=w.luggage.Contains(tc2);if !k{return false}
    if !present{
        if !w.luggage.AddOne(tc2,inflation){return false}
    }else{
        // Original old tcLuggage(tc2) left before independent map
        // callback; inside each callback repeat actual mutable apply
        // and independent getOrElse(tv,0), then signed addition.
        left,found,k:=w.luggage.Get(tc2);if !k||!found{return false}
        rhs,k:=sourceDomainDepthMapTransform(inflation,w.luggageOps,func(tv *TypeVar,d int32)(int32,bool){
            current,found,k:=w.luggage.Get(tc2);if !k||!found{return 0,false}
            old,k:=current.GetOrElse(tv,func()(int32,bool){return 0,true});if !k{return 0,false}
            return d+old,true
        });if !k{return false}
        // Selected bounded cached Int identity only; wider boxed
        // same-reference behavior must not be inferred from value.
        // Technical admission uses retained map metadata, no original
        // callbacks are replayed here.
        valid:=func(m sourceDomainLuggageMap)bool{return m.Each(func(e scalachamp.MapEntry[*TypeVar,int32])bool{return e.Value>=-128&&e.Value<=127})}
        if !valid(left)||!valid(rhs){return false}
        combined,k:=scalachamp.SourceMapConcatActual(left,rhs);if !k||!w.luggage.AddOne(tc2,combined){return false}
    }
    // Original assertion independently then ntcs += tc2 (addOne).
    present,k=w.luggage.Contains(tc2);if !k||!present{return false}
    _,k=ntcs.Add(tc2);return k
}
