// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionVerificationUnit.scala269–285 original function body and
// postcondition verification prefix through actual metadata receivers.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionBodyPrefixWitness struct{
 self *sourceFunctionBodyPrefixWitness
 wrapper *sourceFunctionVerifyWitness
 analysis *sourceFunctionBodyAnalysisWitness
 vectorModule func()bool
 postError func(*silver.Function)(func(silver.Exp)(silver.PartialVerificationError,bool),bool)
}
func(w *sourceFunctionBodyPrefixWitness)known(x *DefaultFunctionsSupporterT)bool{return w!=nil&&w.self==w&&w.wrapper.known(x)&&w.analysis.known(x)&&w.vectorModule!=nil&&w.postError!=nil}
type sourceFunctionBodyPrefix struct{
 self *sourceFunctionBodyPrefix
 supporter *DefaultFunctionsSupporterT
 w *sourceFunctionBodyPrefixWitness
 function *silver.Function
 data *FunctionData
 posts sourcewriterlist.List[silver.Exp]
 body silver.Exp
 postError func(silver.Exp)(silver.PartialVerificationError,bool)
 recorders sourcewritervec.SourceWriterEffectVector[FunctionRecorder]
 pre,post,bodyInfo *NoopAnalysisInfosT
}
func(o *sourceFunctionBodyPrefix)known()bool{return o!=nil&&o.self==o&&o.w.known(o.supporter)&&o.function!=nil&&sourceFunctionDataPhaseOneKnown(o.data)&&o.data.programFunction==o.function&&o.posts.Known()&&o.posts.Len()<=1&&sourcewriterlist.Forall(o.posts,sourceFunctionProduceSimpleKnown)&&sourceEvaluatorSimpleExpressionKnown(o.body)&&o.postError!=nil&&o.recorders.Known()&&sourceNoopAnalysisKnown(o.pre,o.w.analysis.noop)&&sourceNoopAnalysisKnown(o.post,o.w.analysis.noop)&&sourceNoopAnalysisKnown(o.bodyInfo,o.w.analysis.noop)}
func sourceFunctionVerifyPhaseOneData(x *DefaultFunctionsSupporterT,f *silver.Function,w *sourceFunctionVerifyWitness)(*FunctionData,bool){
 if !w.known(x){return nil,false}
 // Same original retained functionData receiver and actual independent
 // name getter as phase zero, without substituting phase-zero admission.
 mapping:=x.sourceFunctionsSupporter.functionData;name:=f.Name()
 key,k:=w.key(f,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
 raw,k:=mapping.Apply(key);if !k{return nil,false}
 d,k:=raw.(*FunctionData);return d,k&&sourceFunctionDataPhaseOneKnown(d)&&d.programFunction==f
}
func sourceFunctionBodyBeforeFold(x *DefaultFunctionsSupporterT,f *silver.Function,w *sourceFunctionBodyPrefixWitness)(*sourceFunctionBodyPrefix,bool){
 if !w.known(x)||f==nil{return nil,false}
 comment:="----- Verification of function body and postcondition -----"
 logger,k:=w.wrapper.logger(x);if !k||logger==nil||!w.wrapper.debug(logger,func()(string,bool){return "\n\n"+comment+"\n",true}){return nil,false}
 p,_,k:=sourceFunctionVerifyProver(x);if !k{return nil,false};p.Comment(func()string{return comment})
 data,k:=sourceFunctionVerifyPhaseOneData(x,f,w.wrapper);if !k{return nil,false}
 posts,k:=silver.ScopedSourceSiliconFunctionContractList(f,true);if !k||posts.Len()>1||!sourcewriterlist.Forall(posts,sourceFunctionProduceSimpleKnown){return nil,false}
 bodyOpt,k:=silver.ScopedSourceSiliconFunctionBody(f);if !k||bodyOpt.IsEmpty(){return nil,false}
 body:=bodyOpt.Get();if !sourceEvaluatorSimpleExpressionKnown(body){return nil,false}
 // Original deferred postcondition closure, not error construction.
 errorFactory,k:=w.postError(f);if !k||errorFactory==nil||!w.vectorModule(){return nil,false}
 recorders:=sourcewritervec.EmptySourceVector[FunctionRecorder]()
 pre,post,bodyInfo,k:=sourceFunctionBodyAnalysis(x,body,w.analysis);if !k{return nil,false}
 o:=&sourceFunctionBodyPrefix{supporter:x,w:w,function:f,data:data,posts:posts,body:body,postError:errorFactory,recorders:recorders,pre:pre,post:post,bodyInfo:bodyInfo};o.self=o
 return o,o.known()
}
