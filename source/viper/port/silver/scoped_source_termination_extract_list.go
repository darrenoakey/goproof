// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala365–393 selected List receiver.
// Actual strategy/reportError callbacks must be bound; no native fallback.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTerminationExtracted struct{exps SourceDomainSeq[Exp];spec sourceoption.Option[*DecreasesSpecification]}
type sourceTerminationTupleCheck func(Exp)bool
type sourceTerminationReport func(*ConsistencyError)bool
func sourceTerminationExtractList(exps sourcewriterlist.List[Exp],check sourceTerminationTupleCheck,report sourceTerminationReport)(*sourceTerminationExtracted,bool){
 if !exps.Known()||check==nil||report==nil{return nil,false}
 partition,known:=sourcewriterlist.PartitionQualified(exps,func(e Exp)(bool,bool){
   if d,ok:=e.(DecreasesClause);ok{return true,sourceTerminationDecreasesKnown(d)}
   return false,sourcePureFunctionNodeOwned(e)
 });if !known{return nil,false}
 decreases,pres,known:=sourcewriterlist.PartitionPairLists[Exp](partition);if !known{return nil,false}
 tuples,known:=sourcewriterlist.CollectQualified(decreases,func(e Exp)(*DecreasesTuple,bool,bool){d,ok:=e.(*DecreasesTuple);return d,ok,true});if !known{return nil,false}
 // Actual complete tupleExpressions flatMap before visitor foreach.
 tupleExps,known:=sourcewriterlist.FlatMapSeq(tuples,func(d *DecreasesTuple)(sourcewriterlist.List[Exp],sourcewritervec.SourceWriterEffectVector[Exp],bool){
    o,k:=sourceDecreasesFields(d);if !k{return sourcewriterlist.List[Exp]{},sourcewritervec.SourceWriterEffectVector[Exp]{},false}
    return o.tuple.list,o.tuple.vector,o.tuple.known()
 });if !known{return nil,false}
 if !sourcewriterlist.Forall(tupleExps,check){return nil,false}
 if tuples.Len()>1{err,k:=sourceNewConsistencyError("Multiple decreases tuple.",sourcewriterlist.Head(tuples).Pos());if !k||!report(err){return nil,false}}
 wildcards,known:=sourcewriterlist.CollectQualified(decreases,func(e Exp)(*DecreasesWildcard,bool,bool){d,ok:=e.(*DecreasesWildcard);return d,ok,true});if !known{return nil,false}
 if wildcards.Len()>1{err,k:=sourceNewConsistencyError("Multiple decreases wildcard.",sourcewriterlist.Head(wildcards).Pos());if !k||!report(err){return nil,false}}
 stars,known:=sourcewriterlist.CollectQualified(decreases,func(e Exp)(*DecreasesStar,bool,bool){d,ok:=e.(*DecreasesStar);return d,ok,true});if !known{return nil,false}
 if stars.Len()>1{err,k:=sourceNewConsistencyError("Multiple decreases star.",sourcewriterlist.Head(stars).Pos());if !k||!report(err){return nil,false}}
 if !tuples.IsEmpty()||!wildcards.IsEmpty()||!stars.IsEmpty(){
   spec,known:=sourceNewDecreasesSpecification(sourcewriterlist.HeadOption(tuples),sourcewriterlist.HeadOption(wildcards),sourcewriterlist.HeadOption(stars))
   if !known{return nil,false}
   return &sourceTerminationExtracted{SourceDomainSeqList(pres),sourceoption.Some(spec)},true
 }
 return &sourceTerminationExtracted{SourceDomainSeqList(exps),sourceoption.None[*DecreasesSpecification]()},true
}
