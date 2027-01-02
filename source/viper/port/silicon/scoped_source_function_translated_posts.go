// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala251–266 actual selected simple postcondition
// translation and independent source analysis-info pair.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceFunctionTranslatedPostsWitness struct{
 self *sourceFunctionTranslatedPostsWitness
 translator *sourceHeapTranslateBodyWitness
 metadata *sourceFunctionDataAxiomMetadataEffects
 predef,seqModule,seqVarargs func()bool
}
func(w *sourceFunctionTranslatedPostsWitness)known(data *FunctionData)bool{return w!=nil&&w.self==w&&(sourceFunctionDataPhaseOneKnown(data)||sourceFunctionDataPhaseTwoKnown(data))&&w.translator.known(data.expressionTranslatorField)&&w.metadata.known()&&data.sourceFunctionPrefix.metadata.effects==w.metadata&&w.predef!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil}
func sourceTranslatedPostPairKnown(p *sourceFunctionsSupporterAxiomPair)bool{return p!=nil&&sourceSelectedTermKnown(p.term)&&sourceAnalysisAxiomInfoKnown(p.info)}
func sourceFunctionPostConditionInfo(data *FunctionData,post silver.Exp,w *sourceFunctionTranslatedPostsWitness)(*DependencyAnalysisAxiomInfo,bool){
 if !w.known(data)||!sourceFunctionProduceSimpleKnown(post){return nil,false}
 // Original AxiomInfo receiver before complete defaultAnalysisInfo
 // .addInfo and independently actual SimpleJoin receiver/arguments.
 return sourceAnalysisAxiomInfoApply(w.metadata.axiom,func()(*NoopAnalysisInfosT,bool){
  n,k:=sourceFunctionDataDefaultInfo(data.sourceFunctionPrefix);if !k{return nil,false}
  a,k:=n.AddInfo(post.Info(),post).(*NoopAnalysisInfosT);if !k||a!=n{return nil,false}
  join,k:=silver.ScopedSourceSiliconNewSinkDownJoin(func()(silver.DependencyAnalysisSourceInfo,bool){
   return silver.ScopedSourceSiliconCreateAnalysisExpInfo(func()(silver.Exp,bool){return post,true},w.metadata.expInfo)
  },w.metadata.join);if !k{return nil,false}
  r,k:=a.WithJoinInfo(join).(*NoopAnalysisInfosT);return r,k&&r==a
 },func()(string,bool){return data.programFunction.Name(),true})
}
func sourceFunctionTranslatedPostsWithInfo(data *FunctionData,w *sourceFunctionTranslatedPostsWitness)(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair],bool){
 var no sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]
 if !w.known(data){return no,false}
 raw,k:=data.translatedPostsWithInfo.GetQualified(func()(any,bool){
  if !w.predef()||!sourceFunctionDataPhaseOneKnown(data){return nil,false}
  posts,k:=silver.ScopedSourceSiliconFunctionContractList(data.programFunction,true);if !k{return nil,false}
  if posts.IsEmpty(){if !w.seqModule()||!w.seqVarargs(){return nil,false};return sourcewriterlist.Nil[*sourceFunctionsSupporterAxiomPair](),true}
  // Original independent programFunction.posts before complete
  // flatMap topLevelConjuncts then strict map of translated pairs.
  posts,k=silver.ScopedSourceSiliconFunctionContractList(data.programFunction,true);if !k{return nil,false}
  tlcs,k:=sourcewriterlist.FlatMapListIteratorQualified(posts,func(p silver.Exp)(sourcewriterlist.List[silver.Exp],bool){return silver.ScopedSourceProducerTopLevelConjuncts(p)});if !k{return nil,false}
  return sourcewriterlist.MapQualified(tlcs,func(post silver.Exp)(*sourceFunctionsSupporterAxiomPair,bool){
   if !sourceFunctionProduceSimpleKnown(post){return nil,false}
   // Translator receiver before program/Seq(p)/this and actual head,
   // then independent postConditionInfo in fresh Tuple2.
   translator:=data.expressionTranslatorField
   if !w.seqModule()||!w.seqVarargs(){return nil,false};actual:=sourcewriterlist.Literal(post)
   translated,k:=sourceHeapTranslatePostcondition(translator,data.program,actual,data,w.translator);if !k||translated.IsEmpty(){return nil,false}
   term:=sourcewriterlist.Head(translated)
   info,k:=sourceFunctionPostConditionInfo(data,post,w);if !k{return nil,false}
   pair:=&sourceFunctionsSupporterAxiomPair{term:term,info:info};return pair,sourceTranslatedPostPairKnown(pair)
  })
 },func(v any)bool{l,k:=v.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return k&&l.Known()&&sourcewriterlist.Forall(l,sourceTranslatedPostPairKnown)})
 if !k{return no,false};l,k:=raw.(sourcewriterlist.List[*sourceFunctionsSupporterAxiomPair]);return l,k&&l.Known()
}
func sourceFunctionTranslatedPosts(data *FunctionData,w *sourceFunctionTranslatedPostsWitness)(sourcewriterlist.List[Term],bool){
 var no sourcewriterlist.List[Term]
 if !w.known(data){return no,false}
 raw,k:=data.translatedPosts.GetQualified(func()(any,bool){
  info,k:=sourceFunctionTranslatedPostsWithInfo(data,w);if !k{return nil,false}
  return sourcewriterlist.MapQualified(info,func(p *sourceFunctionsSupporterAxiomPair)(Term,bool){if !sourceTranslatedPostPairKnown(p){return nil,false};return p.term,true})
 },func(v any)bool{l,k:=v.(sourcewriterlist.List[Term]);return k&&l.Known()&&sourcewriterlist.Forall(l,sourceSelectedTermKnown)})
 if !k{return no,false};l,k:=raw.(sourcewriterlist.List[Term]);return l,k&&l.Known()
}
