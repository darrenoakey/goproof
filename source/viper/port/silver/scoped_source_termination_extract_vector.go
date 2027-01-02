// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala365–393 selected actual Vector receiver.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationVectorHead[A any](v sourcewritervec.SourceWriterEffectVector[A])sourceoption.Option[A]{
 if v.Len()==0{return sourceoption.None[A]()};return sourceoption.Some(v.At(0))
}
func sourceTerminationExtractVector(exps sourcewritervec.SourceWriterEffectVector[Exp],check sourceTerminationTupleCheck,report sourceTerminationReport)(*sourceTerminationExtracted,bool){
 if !exps.Known()||check==nil||report==nil{return nil,false}
 partition,known:=sourcewritervec.PartitionQualified(exps,func(e Exp)(bool,bool){
   if d,ok:=e.(DecreasesClause);ok{return true,sourceTerminationDecreasesKnown(d)}
   return false,sourcePureFunctionNodeOwned(e)
 });if !known{return nil,false}
 decreases,pres:=partition.Left(),partition.Right()
 tuples,known:=sourcewritervec.CollectQualified(decreases,func(e Exp)(*DecreasesTuple,bool,bool){d,ok:=e.(*DecreasesTuple);return d,ok,true});if !known{return nil,false}
 var flat []Exp
 for i:=0;i<tuples.Len();i++{
    o,k:=sourceDecreasesFields(tuples.At(i));if !k||!o.tuple.known(){return nil,false}
    if o.tuple.list.Known(){o.tuple.list.Each(func(e Exp){flat=append(flat,e)})}else{for j:=0;j<o.tuple.vector.Len();j++{flat=append(flat,o.tuple.vector.At(j))}}
 }
 tupleExps,known:=sourcewritervec.BuildFrom(tuples,flat);if !known{return nil,false}
 for i:=0;i<tupleExps.Len();i++{if !check(tupleExps.At(i)){return nil,false}}
 if tuples.Len()>1{err,k:=sourceNewConsistencyError("Multiple decreases tuple.",tuples.At(0).Pos());if !k||!report(err){return nil,false}}
 wildcards,known:=sourcewritervec.CollectQualified(decreases,func(e Exp)(*DecreasesWildcard,bool,bool){d,ok:=e.(*DecreasesWildcard);return d,ok,true});if !known{return nil,false}
 if wildcards.Len()>1{err,k:=sourceNewConsistencyError("Multiple decreases wildcard.",wildcards.At(0).Pos());if !k||!report(err){return nil,false}}
 stars,known:=sourcewritervec.CollectQualified(decreases,func(e Exp)(*DecreasesStar,bool,bool){d,ok:=e.(*DecreasesStar);return d,ok,true});if !known{return nil,false}
 if stars.Len()>1{err,k:=sourceNewConsistencyError("Multiple decreases star.",stars.At(0).Pos());if !k||!report(err){return nil,false}}
 if tuples.Len()!=0||wildcards.Len()!=0||stars.Len()!=0{
   spec,known:=sourceNewDecreasesSpecification(sourceTerminationVectorHead(tuples),sourceTerminationVectorHead(wildcards),sourceTerminationVectorHead(stars))
   if !known{return nil,false}
   return &sourceTerminationExtracted{SourceDomainSeqVector(pres),sourceoption.Some(spec)},true
 }
 return &sourceTerminationExtracted{SourceDomainSeqVector(exps),sourceoption.None[*DecreasesSpecification]()},true
}
