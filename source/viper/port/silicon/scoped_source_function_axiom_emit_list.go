// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala216/217,320–323 selected actual
// expanded List varargs (rather than a fresh reference ArraySeq).
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceFunctionEmitAxiomList(x *DefaultFunctionsSupporterT,args sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],w *sourceFunctionAxiomEmitWitness)bool{
 if !w.known(x)||!args.Known()||args.Len()>1{return false}
 if args.IsEmpty(){return sourceFunctionEmitAxiomEmpty(x,args,w)}
 // Original actual prover before independent IOS receiver, complete
 // actual List.map, result retained by actual IOS.from actual iterator.
 p,ops,k:=sourceFunctionVerifyProver(x);if !k||!w.terms.module(){return false}
 terms,k:=sourcewriterlist.MapQualified(args,func(pair *sourceFunctionsSupporterAxiomPair)(Term,bool){if !sourceFunctionAxiomPairKnown(pair){return nil,false};return pair.term,true});if !k{return false}
 set,k:=sourceBuiltinOrderedFromActualIterator(w.terms,func()(func()(bool,bool),func()(Term,bool),bool){
  it,k:=sourcewriterlist.NewSourceListIterator(terms);if !k{return nil,nil,false};return it.HasNext,it.Next,true
 });if !k||p.sourceStdIO.debug{return false}
 if !set.foreach(func(t Term)bool{return sourceZ3ProverAssume(p,t,ops)}){return false}
 // Original Vector1.appendedAll0 first append1IfSpace selected List.
 // List knownSize=-1; sizeCompare available width and repeated size
 // before head, selected logical singleton and fitting positive Vector.
 o:=x.sourceFunctionsSupporter;before:=o.emitted
 if !before.Known()||before.Len()==0||before.Len()>=32{return false}
 if args.Len()>32-before.Len()||args.Len()!=1{return false}
 pair:=sourcewriterlist.Head(args);if !sourceFunctionAxiomPairKnown(pair){return false}
 result,k:=sourcewritervec.AppendOne(before,pair);if !k{return false};o.emitted=result;return true
}
