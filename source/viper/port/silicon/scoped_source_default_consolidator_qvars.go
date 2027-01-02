// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original State.functionRecorderQuantifiedVariables and
// ActualFunctionRecorder.arguments selected Left, Noop None.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceConsolidationQVarsWitness struct{self *sourceConsolidationQVarsWitness;someModule,seqModule func()bool}
func(w *sourceConsolidationQVarsWitness)known()bool{return w!=nil&&w.self==w&&w.someModule!=nil&&w.seqModule!=nil}
func sourceConsolidationRecorderArguments(fr FunctionRecorder,w *sourceConsolidationQVarsWitness)(sourceoption.Option[sourcewriterlist.List[*sourceStateQuantifiedPair]],bool){
 var no sourceoption.Option[sourcewriterlist.List[*sourceStateQuantifiedPair]]
 if !w.known(){return no,false}
 switch actual:=fr.(type){
 case *NoopFunctionRecorderT:
  if !sourceNoopRecorderKnown(actual){return no,false}
  return sourceoption.None[sourcewriterlist.List[*sourceStateQuantifiedPair]](),true
 case *ActualFunctionRecorder:
  if !sourceActualRecorderKnown(actual)||!w.someModule(){return no,false}
  // Original _data Left actual retained FunctionData, Some receiver
  // before independently demanded args.zip(argExps).
  data:=actual.sourceActualRecorder.data.prefix
  if !sourceFunctionDataInitialKnown(data.self){return no,false}
  left:=data.arguments.argumentsDuringVerification
  right:=data.arguments.argumentExpsDuringVerification
  // Original StrictOptimizedIterableOps.zip fresh builder then left
  // and right iterators, independent hasNext and left/right next.
  builder:=sourcewriterlist.NewSourceAppendOnlyListBuffer[*sourceStateQuantifiedPair]()
  a,k:=sourcewriterlist.NewSourceListIterator(left);if !k{return no,false}
  b,k:=sourcewriterlist.NewSourceListIterator(right);if !k{return no,false}
  for{more,k:=a.HasNext();if !k{return no,false};if !more{break};more,k=b.HasNext();if !k{return no,false};if !more{break}
   v,k:=a.Next();if !k||!sourceVarKnown(v){return no,false};exp,k:=b.Next();if !k||!exp.Known()||!exp.IsEmpty(){return no,false}
   if !builder.AddOne(&sourceStateQuantifiedPair{v:v,exp:exp}){return no,false}
  }
  args,k:=builder.Result();if !k{return no,false};return sourceoption.Some(args),true
 }
 return no,false
}
func sourceConsolidationQVars(s *State,w *sourceConsolidationQVarsWitness)(sourcewriterlist.List[*Var],bool){
 var no sourcewriterlist.List[*Var]
 if !w.known()||!(sourceMethodExecutionStateKnown(s)||sourceSpecificationStateKnown(s)){return no,false}
 state:=s.sourceInitialState;var recorder FunctionRecorder
 if sourceMethodExecutionStateKnown(s){recorder=state.recorder}else{recorder=state.functionRecorder}
 // Original functionRecorder.arguments.fold by-name Seq.empty
 // only on None; Some returns exact retained argument List.
 opt,k:=sourceConsolidationRecorderArguments(recorder,w);if !k||!opt.Known(){return no,false}
 var args sourcewriterlist.List[*sourceStateQuantifiedPair]
 if opt.IsEmpty(){if !w.seqModule(){return no,false};args=sourcewriterlist.Nil[*sourceStateQuantifiedPair]()}else{args=opt.Get()}
 // Original ++ packagingWandSnapshots then complete strict map(_._1).
 packaging:=state.packaging;if !packaging.Known()||!packaging.IsEmpty(){return no,false}
 combined:=sourcewriterlist.Concat(args,packaging)
 return sourcewriterlist.MapQualified(combined,func(pair *sourceStateQuantifiedPair)(*Var,bool){
  if pair==nil||!sourceVarKnown(pair.v){return nil,false};return pair.v,true
 })
}
