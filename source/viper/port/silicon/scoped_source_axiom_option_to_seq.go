// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Scala 2.13.18 Option implicit Iterable conversion or IterableOnce
// extension, exact compiler-selected route must be supplied by witness.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceAxiomOptionToSeqWitness struct{
 self *sourceAxiomOptionToSeqWitness
 // Actual compiler binding, never inferred from logical Option contents.
 optionIterableRoute func()(bool,bool)
 optionModule,iterableModule,iterableSingleClass func()bool
 extensionModule,extensionClass func()bool
 seqModule,iteratorModule,iteratorSingleClass func()bool
}
func(w *sourceAxiomOptionToSeqWitness)known()bool{return w!=nil&&w.self==w&&w.optionIterableRoute!=nil&&w.optionModule!=nil&&w.iterableModule!=nil&&w.iterableSingleClass!=nil&&w.extensionModule!=nil&&w.extensionClass!=nil&&w.seqModule!=nil&&w.iteratorModule!=nil&&w.iteratorSingleClass!=nil}
type sourceAxiomOptionIterable struct{value *sourceFunctionsSupporterAxiomPair;empty bool}
func sourceAxiomOptionToSeq(o sourceoption.Option[*sourceFunctionsSupporterAxiomPair],w *sourceAxiomOptionToSeqWitness)(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]
 if !o.Known()||!w.known(){return no,false}
 direct,k:=w.optionIterableRoute();if !k{return no,false}
 var iterable *sourceAxiomOptionIterable
 if direct{
  // Original Option.option2Iterable then Iterable.empty/single,
  // receiver before actual Some.get and fresh AbstractIterable.
  if !w.optionModule(){return no,false}
  empty:=o.IsEmpty()
  if !w.iterableModule(){return no,false}
  if empty{return sourceAxiomEmptyIterableSeq(w)}
  v:=o.Get();if !sourceFunctionAxiomPairKnown(v)||!w.iterableSingleClass(){return no,false}
  iterable=&sourceAxiomOptionIterable{value:v}
 }else{
  // Original IterableOnce extension implicit receiver and wrapper.
  if !w.extensionModule()||!w.extensionClass(){return no,false}
 }
 if !w.seqModule(){return no,false}
 // Actual List.from / Nil.prependedAll selected knownSize 0.
 if iterable==nil&&o.IsEmpty(){return sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair](),true}
 // Original positive iterator receiver then value capture and fresh
 // Iterator.single; independent first hasNext, next consumed before
 // new cons and second hasNext. Logical backing/fence only.
 if !w.iteratorModule(){return no,false}
 var value *sourceFunctionsSupporterAxiomPair
 if iterable!=nil{value=iterable.value}else{value=o.Get()}
 if !sourceFunctionAxiomPairKnown(value)||!w.iteratorSingleClass(){return no,false}
 consumed:=false
 hasNext:=func()bool{return !consumed}
 if !hasNext(){return no,false};consumed=true
 out:=sourcewriterlist.Cons(value,sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair]())
 if hasNext(){return no,false};return out,true
}
func sourceAxiomEmptyIterableSeq(w *sourceAxiomOptionToSeqWitness)(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],bool){
 // Original Iterable.empty actual immutable List, toSeq returns same
 // canonical Nil. Actual Seq module is independently demanded.
 return sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair](),w.seqModule()
}
