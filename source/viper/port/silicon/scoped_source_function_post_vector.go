// Scala 2.13.18 Vector.appendedAll on actual strict List suffix,
// FunctionVerificationUnit retained postConditionAxiomsWithInfo.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceFunctionAppendPostVector(before sourcewritervec.SourceWriterEffectVector[*sourceFunctionsSupporterAxiomPair],args sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],vectorModule func()bool)(sourcewritervec.SourceWriterEffectVector[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewritervec.SourceWriterEffectVector[*sourceFunctionsSupporterAxiomPair]
 if !before.Known()||!args.Known()||before.Len()+args.Len()>32||vectorModule==nil{return no,false}
 // Original Nil.knownSize=0 returns the actual receiver. Positive
 // List.knownSize=-1 instead delegates to super.appendedAll, even
 // for a singleton, before any Vector1.appendedAll0 fast path.
 if args.IsEmpty(){return before,true}
 if !vectorModule(){return no,false}
 // Original StrictOptimizedSeqOps.appendedAll -> strictOptimizedConcat:
 // fresh iterableFactory.newBuilder, actual addAll(this: Vector)
 // then independent List iterator addAll, then result.
 builder,k:=sourcewritervec.NewSourceFittingVectorBuilder[*sourceFunctionsSupporterAxiomPair,*sourceFunctionsSupporterAxiomPair](before);if !k||!builder.AddVector(before){return no,false}
 it,k:=sourcewriterlist.NewSourceListIterator(args);if !k{return no,false}
 for{more,k:=it.HasNext();if !k{return no,false};if !more{break};pair,k:=it.Next();if !k||!sourceFunctionAxiomPairKnown(pair)||!builder.AddOne(pair){return no,false}}
 return builder.Result()
}
