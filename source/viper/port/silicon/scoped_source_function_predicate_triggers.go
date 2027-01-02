// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala296–330 original selected no recursive calls,
// complete actual formals.map and canonical Vector0 filter/map.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionPredicateTriggersWitness struct{
 self *sourceFunctionPredicateTriggersWitness
 functions,seqModule,seqVarargs,vectorModule,packageModule,mapModule,vectorEmptyIterator func()bool
}
func(w *sourceFunctionPredicateTriggersWitness)known()bool{return w!=nil&&w.self==w&&w.functions!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil&&w.vectorModule!=nil&&w.packageModule!=nil&&w.mapModule!=nil&&w.vectorEmptyIterator!=nil}
func sourceFunctionPredicateTriggers(data *FunctionData,w *sourceFunctionPredicateTriggersWitness)(scala21318treeseqmap.SourceValueTreeSeqMap,bool){
 var no scala21318treeseqmap.SourceValueTreeSeqMap
 if !sourceFunctionDataPhaseTwoKnown(data)||!w.known(){return no,false}
 raw,k:=data.predicateTriggers.GetQualified(func()(any,bool){
  calls,k:=silver.ScopedSourceRecursiveCallsSimple(data.programFunction,w.functions,w.seqModule,w.seqVarargs);if !k||!calls.IsEmpty(){return nil,false}
  // Original outerUnfoldings flatMap(_._2.headOption) on actual Nil.
  outer,k:=sourcewriterlist.FlatMapActualOption(calls,func(*silver.ScopedSourceRecursiveCallPair)(sourceoption.Option[*silver.Unfolding],bool){return sourceoption.None[*silver.Unfolding](),false});if !k||!outer.IsEmpty(){return nil,false}
  if !w.vectorModule(){return nil,false}
  predicateAccesses:=sourcewritervec.EmptySourceVector[*silver.PredicateAccess]()
  // Independent complete programFunction.formalArgs.map(_.localVar).
  formals,k:=silver.ScopedSourceSiliconFunctionFormals(data.programFunction);if !k{return nil,false}
  _,k=silver.ScopedSourceSiliconMapSeq(formals,func(a *silver.LocalVarDecl)(silver.AbstractLocalVar,bool){if a==nil||a.Self()!=a{return nil,false};v:=a.LocalVar();return v,silver.SourceLocalVarAdmitted(v)});if !k{return nil,false}
  // Original Vector0.filterImpl returns same empty receiver without
  // callback. Actual package.toMap receiver before Vector0.map.
  if !predicateAccesses.Known()||predicateAccesses.Len()!=0||!w.packageModule(){return nil,false}
  pairs,k:=sourcewritervec.Map(predicateAccesses,func(*silver.PredicateAccess)(*scala21318treeseqmap.SourceValueTreeSeqPair,bool){return nil,false});if !k||!w.mapModule(){return nil,false}
  return scala21318treeseqmap.EmptySourceValueTreeSeqMap().ConcatEmptyVector(pairs,w.vectorEmptyIterator)
 },func(v any)bool{m,k:=v.(scala21318treeseqmap.SourceValueTreeSeqMap);if !k||!m.Known(){return false};n,k:=m.Size();return k&&n==0})
 if !k{return no,false};m,k:=raw.(scala21318treeseqmap.SourceValueTreeSeqMap);return m,k&&m.Known()
}
