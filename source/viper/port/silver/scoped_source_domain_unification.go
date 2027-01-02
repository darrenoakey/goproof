// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.findNecessaryTypeInstances local
// tryUnify/tryUnifys/tryUnifyWithDefault and complete.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDomainUnifyMap=scalachamp.Map[*TypeVar,Type]
type sourceDomainUnifyPair struct{left,right Type}
func sourceDomainUnifyType(t1,t2 Type,s sourceDomainUnifyMap)(sourceoption.Option[sourceDomainUnifyMap],bool){
    none:=sourceoption.None[sourceDomainUnifyMap]()
    if !s.Valid()||!sourceDomainGroundTypeKnown(t1){return none,false}
    // Original assert(t2.isConcrete) before matching fresh pair.
    concrete,k:=sourceSelectedTypeConcrete(t2);if !k||!concrete{return none,false}
    matched:=&sourceDomainUnifyPair{t1,t2}
    if tv,yes:=matched.left.(*TypeVar);yes{
        present,k:=s.Contains(tv);if !k{return none,false}
        if present{
            value,k:=s.ApplyQualified(tv);if !k{return none,false}
            equal,k:=SourceTypeEqual(value,matched.right);if !k{return none,false};if equal{return sourceoption.Some(s),true};return none,true
        }
        // Original fresh tv -> t2 then immutable map.+ and Some.
        pair:=NewScopedSourceTypeBinding(tv,matched.right);if !pair.known(){return none,false}
        next,k:=s.Updated(pair.key,pair.value);if !k{return none,false};return sourceoption.Some(next),true
    }
    if g1,yes:=matched.left.(GenericType);yes{
        if g2,yes:=matched.right.(GenericType);yes{
            name1,name2:=g1.GenericName(),g2.GenericName()
            equal,k:=SourceCauseStringEqual(name1,name2);if !k{return none,false};if !equal{return none,true}
            args1,k:=sourceChopperUsageTypeArguments(g1);if !k{return none,false}
            args2,k:=sourceChopperUsageTypeArguments(g2);if !k{return none,false}
            return sourceDomainUnifyTypes(args1,args2,s)
        }
    }
    equal,k:=SourceTypeEqual(matched.left,matched.right);if !k{return none,false};if equal{return sourceoption.Some(s),true};return none,true
}
func sourceDomainUnifyTypes(ts1,ts2 SourceDomainSeq[Type],s sourceDomainUnifyMap)(sourceoption.Option[sourceDomainUnifyMap],bool){
    none:=sourceoption.None[sourceDomainUnifyMap]()
    if !ts1.known()||!ts2.known()||!s.Valid(){return none,false}
    // Original complete independent sizes before Some(s) and strict
    // complete zip of fresh tuples, receiver family retained.
    size1,size2:=sourceTerminationSeqLength(ts1),sourceTerminationSeqLength(ts2);if size1!=size2{return none,false}
    result:=sourceoption.Some(s)
    zipped,k:=sourceDomainStrictZip(ts1,ts2,func(a,b Type)*sourceDomainUnifyPair{return &sourceDomainUnifyPair{a,b}});if !k{return none,false}
    known:=true
    each:=func(pair *sourceDomainUnifyPair)bool{
        if pair==nil{known=false;return false}
        if result.IsEmpty(){return false} // original nonlocal return None
        result,known=sourceDomainUnifyType(pair.left,pair.right,result.Get())
        return known
    }
    if zipped.list.Known(){sourcewriterlist.Forall(zipped.list,each)}else{for i:=0;i<zipped.vector.Len();i++{if !each(zipped.vector.At(i)){break}}}
    return result,known
}
func sourceDomainUnifyComplete(ts sourceDomainUnifyMap,tvs SourceDomainSeq[*TypeVar],defaultType func()(Type,bool))(sourceDomainUnifyMap,bool){
    var no sourceDomainUnifyMap
    if !ts.Valid()||!tvs.known()||defaultType==nil{return no,false}
    pairs,k:=sourceLibrarySeqMap(tvs,func(tv *TypeVar)(*ScopedSourceTypeBinding,bool){
        if !sourceDomainTypeKeyKnown(tv){return nil,false}
        // Original map.getOrElse by-name Program.defaultType demand
        // only on absence. Actual default Int owner, not invented default.
        v,k:=ts.GetOrElse(tv,func()(Type,bool){v,k:=defaultType();return v,k&&v==Int});if !k{return nil,false}
        p:=NewScopedSourceTypeBinding(tv,v);return p,p.known()
    });if !k{return no,false}
    if pairs.list.Known()&&pairs.list.IsEmpty()||pairs.vector.Known()&&pairs.vector.Len()==0{return scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory)}
    // Original complete receiver-family map before toMap factory
    // builder and actual source iterator of fresh binding pairs.
    b,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return no,false}
    it,k:=sourceOpenDomainSeqIterator(pairs);if !k{return no,false}
    for{more,k:=it.hasNext();if !k{return no,false};if !more{break};p,k:=it.next();if !k||!p.known()||!b.Add(p.key,p.value){return no,false}}
    return b.Result(),true
}
func sourceDomainUnifyWithDefault(tvs SourceDomainSeq[*TypeVar],ts1,ts2 SourceDomainSeq[Type],defaultType func()(Type,bool))(sourceoption.Option[sourceDomainUnifyMap],bool){
    none:=sourceoption.None[sourceDomainUnifyMap]()
    m,k:=scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return none,false}
    result,k:=sourceDomainUnifyTypes(ts1,ts2,m);if !k{return none,false};if result.IsEmpty(){return none,true}
    completed,k:=sourceDomainUnifyComplete(result.Get(),tvs,defaultType);if !k{return none,false};return sourceoption.Some(completed),true
}
