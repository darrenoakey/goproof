// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionVerificationUnit.scala320–323 and ProverLike.assumeAxioms.
// Selected singleton reference varargs and fitting Vector backing.
package silicon
import("gobra-direct/viper/deps/sourcearrayseq";"gobra-direct/viper/deps/sourcewritervec")

type sourceFunctionAxiomEmitWitness struct{
 self *sourceFunctionAxiomEmitWitness
 wrapper *sourceFunctionVerifyWitness
 terms *sourceBuiltinOrderedWitness[Term]
 keys *sourceBuiltinKeyAuthority
 wrap func(*sourceFunctionsSupporterAxiomPair)bool
 // Actual ArraySeq.ofRef.elemTag.runtimeClass == classOf[AnyRef].
 // No guessed JVM class or physical array reuse admitted.
 anyRefClass func(sourcearrayseq.ArraySeq[*sourceFunctionsSupporterAxiomPair])(bool,bool)
}
func(w *sourceFunctionAxiomEmitWitness)known(x *DefaultFunctionsSupporterT)bool{
 return w!=nil&&w.self==w&&w.wrapper.known(x)&&w.terms.known()&&w.keys.known()&&w.terms.keys==w.keys.axioms&&w.keys.terms.factories==w.wrapper.factories&&w.wrap!=nil&&w.anyRefClass!=nil
}
func sourceFunctionAxiomPairKnown(p *sourceFunctionsSupporterAxiomPair)bool{
 if p==nil||!sourceAnalysisAxiomInfoKnown(p.info){return false};q,k:=p.term.(*Quantification);return k&&sourceQuantificationKnown(q)
}
func sourceFunctionEmitAxiomOne(x *DefaultFunctionsSupporterT,pair *sourceFunctionsSupporterAxiomPair,w *sourceFunctionAxiomEmitWitness)bool{
 if !w.known(x)||!sourceFunctionAxiomPairKnown(pair){return false}
 // Original caller supplies fresh one-reference varargs array.
 args,k:=sourcearrayseq.WrapSourceRefOne(pair,w.wrap);if !k{return false}
 // Original prover receiver before independently demanded IOS
 // companion, complete ArraySeq.map, and actual IOS.from builder.
 p,ops,k:=sourceFunctionVerifyProver(x);if !k||!w.terms.module(){return false}
 terms,k:=sourcearrayseq.Map(args,func(t *sourceFunctionsSupporterAxiomPair)(Term,bool){return t.term,sourceFunctionAxiomPairKnown(t)});if !k{return false}
 b,k:=sourceBuiltinOrderedNewBuilder(w.terms);if !k||!sourcearrayseq.ForeachSourceIterator(terms,b.add){return false}
 set,k:=b.result();if !k||p.sourceStdIO.debug{return false}
 if !set.foreach(func(t Term)bool{return sourceZ3ProverAssume(p,t,ops)}){return false}
 // Original emittedFunctionAxiomsWithInfo ++ axiom. Actual singleton
 // ArraySeq suffix knownSize positive. Vector0 calls Vector.from,
 // which reads elemTag before chosen copy/reuse and creates Vector1.
 o:=x.sourceFunctionsSupporter;before:=o.emitted
 if !before.Known()||args.Len()!=1||before.Len()>=32{return false}
 if before.Len()==0{
  if !o.witness.vectorModule(){return false}
  same,k:=w.anyRefClass(args);if !k||same{return false}
  // Selected original other-Iterable path allocates a one-slot
  // array and copyToArray retains the exact same tuple occurrence.
  // AnyRef physical backing reuse and physical copy held.
  a,k:=args.At(0);if !k{return false}
  o.emitted,k=sourcewritervec.BuildFrom(before,[]*sourceFunctionsSupporterAxiomPair{a});return k
 }
 // Actual Vector1.appendedAll0 first tries append1IfSpace.
 // Actual Iterable suffix sizeCompare(WIDTH-len), then singleton size
 // and head, copied append with no generic foreach fallback.
 if args.Len()>32-before.Len()||args.Len()!=1{return false}
 value,k:=args.At(0);if !k{return false}
 result,k:=sourcewritervec.AppendOne(before,value);if !k{return false}
 o.emitted=result;return true
}
