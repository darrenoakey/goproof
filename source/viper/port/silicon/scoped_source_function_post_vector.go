// Scala 2.13.18 Vector.appendedAll actual selected singleton List
// and FunctionVerificationUnit retained postConditionAxiomsWithInfo.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceFunctionAppendPostVector(before sourcewritervec.SourceWriterEffectVector[*sourceFunctionsSupporterAxiomPair],args sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],vectorModule func()bool)(sourcewritervec.SourceWriterEffectVector[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewritervec.SourceWriterEffectVector[*sourceFunctionsSupporterAxiomPair]
 if !before.Known()||!args.Known()||args.Len()>1||before.Len()+args.Len()>32||vectorModule==nil{return no,false}
 if args.IsEmpty(){return before,true}
 if before.Len()==0{
  if !vectorModule(){return no,false}
  // Original Vector0.appendedAll0 -> Vector.from positive List
  // (knownSize=-1), fresh VectorBuilder before actual List iterator.
  builder,k:=sourcewritervec.NewSourceFittingVectorBuilder[*sourceFunctionsSupporterAxiomPair,*sourceFunctionsSupporterAxiomPair](before);if !k{return no,false}
  it,k:=sourcewriterlist.NewSourceListIterator(args);if !k{return no,false}
  for{more,k:=it.HasNext();if !k{return no,false};if !more{break};pair,k:=it.Next();if !k||!sourceFunctionAxiomPairKnown(pair)||!builder.AddOne(pair){return no,false}}
  return builder.Result()
 }
 // Original Vector1 append1IfSpace selected one fitting List element,
 // sizeCompare and independent singleton size then head.
 if args.Len()>32-before.Len()||args.Len()!=1{return no,false}
 pair:=sourcewriterlist.Head(args);if !sourceFunctionAxiomPairKnown(pair){return no,false}
 return sourcewritervec.AppendOne(before,pair)
}
