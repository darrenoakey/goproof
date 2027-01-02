// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original DefaultMainVerifier.scala477–503 static preamble selected.
package silicon
import("strconv";"gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceStaticPreambleEffects struct{
 self *sourceStaticPreambleEffects;verifier DefaultMainVerifier;config *Config
 comments *sourceAllProversCommentEffects
 reader func(DefaultMainVerifier)(*SMTLib2PreambleReader,bool)
 staticPreamble func(Prover)(string,bool)
 randomizeSeeds func(*Config)(bool,bool)
 randomizeSeedName func(*Config)(string,bool)
 randomizeSeedsOptions func(Prover)(sourcewriterlist.List[string],bool)
 randomModule *sourceScalaRandomModuleWitness
 configArgs func(*Config)(*scala21318treeseqmap.ConfigTreeSeqMap,bool)
 reporter func(DefaultMainVerifier)(silver.Reporter,bool)
 report func(silver.Reporter,silver.Message)bool
 logger func(DefaultMainVerifier)(Logger,bool)
 info func(Logger,string)bool
 emit func(ProverLike,sourcewriterlist.List[string])bool
 emitSettings func(ProverLike,sourcewriterlist.List[string])bool
}
func(w *sourceStaticPreambleEffects)known(v DefaultMainVerifier)bool{return w!=nil&&w.self==w&&v!=nil&&w.verifier==v&&w.config!=nil&&w.comments.known(v)&&w.reader!=nil&&w.staticPreamble!=nil&&w.randomizeSeeds!=nil&&w.configArgs!=nil&&w.reporter!=nil&&w.report!=nil&&w.logger!=nil&&w.info!=nil&&w.emit!=nil&&w.emitSettings!=nil}
func sourceStaticPreambleName(v DefaultMainVerifier,w *sourceStaticPreambleEffects)(string,bool){
 decider,k:=w.comments.decider(v);if !k||decider==nil{return "",false}
 prover,k:=w.comments.prover(decider);if !k||prover==nil{return "",false}
 return w.staticPreamble(prover)
}
func sourcePreambleEmit(r *SMTLib2PreambleReader,lines sourcewriterlist.List[string],sink AllProvers,options bool,w *sourceStaticPreambleEffects)bool{
 if r==nil||!r.sourcePreamble.known(r)||!lines.Known(){return false}
 p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(p.mainVerifier){return false}
 // Original reader.emitPreamble dispatch, and actual AllProvers
 // emitSettings/emit Iterable: decider.prover then pooledVerifiers.
 effect:=w.emit;if options{effect=w.emitSettings}
 d,k:=w.comments.decider(p.mainVerifier);if !k||d==nil{return false}
 prover,k:=w.comments.prover(d);if !k||prover==nil||!effect(prover,lines){return false}
 manager,k:=w.comments.poolManager(p.mainVerifier);if !k||manager==nil{return false}
 pooled,k:=w.comments.pooled(manager);return k&&pooled!=nil&&effect(pooled,lines)
}
func sourcePreambleEmitResource(r *SMTLib2PreambleReader,resource string,sink AllProvers,options bool,w *sourceStaticPreambleEffects)bool{
 if r==nil{return false};lines,k:=sourcePreambleRead(r,resource,r.sourcePreamble);return k&&sourcePreambleEmit(r,lines,sink,options,w)
}
func sourceEmitStaticPreamble(v DefaultMainVerifier,sink AllProvers,w *sourceStaticPreambleEffects)bool{
 if !w.known(v)||sink==nil{return false}
 if !sourceAllProversComment(sink,func()(string,bool){name,k:=sourceStaticPreambleName(v,w);return "\n; "+name,k},w.comments){return false}
 // Actual resource reader receiver before independent decider/prover/staticPreamble.
 reader,k:=w.reader(v);if !k||reader==nil{return false}
 resource,k:=sourceStaticPreambleName(v,w);if !k||!sourcePreambleEmitResource(reader,resource,sink,true,w){return false}
 random,k:=w.randomizeSeeds(w.config);if !k{return false}
 if random{
  if w.randomizeSeedName==nil||w.randomizeSeedsOptions==nil||!w.randomModule.known(){return false}
  if !sourceAllProversComment(sink,func()(string,bool){name,k:=w.randomizeSeedName(w.config);return "\n; Randomise seeds [--"+name+"]",k},w.comments){return false}
  d,k:=w.comments.decider(v);if !k||d==nil{return false};prover,k:=w.comments.prover(d);if !k||prover==nil{return false}
  keys,k:=w.randomizeSeedsOptions(prover);if !k||!keys.Known(){return false}
  // Actual concrete source Seq List strict map. Separate original
  // singleton Random demand per output callback, actual nextInt(10000).
  options,k:=sourcewriterlist.MapQualified(keys,func(key string)(string,bool){
   random,k:=sourceScalaRandomModuleValue(w.randomModule);if !k{return "",false};seed,k:=sourceScalaRandomNextInt(random,10000);if !k{return "",false}
   return "(set-option :"+key+" "+strconv.FormatInt(int64(seed),10)+")",true
  });if !k{return false}
  reader,k:=w.reader(v);if !k||!sourcePreambleEmit(reader,options,sink,true,w){return false}
 }
 config,k:=w.configArgs(w.config);if !k{return false}
 lines,k:=scala21318treeseqmap.SourceConfigMapOptionLines(config);if !k{return false}
 if !lines.IsEmpty(){
  config,k:=w.configArgs(w.config);if !k{return false};text,k:=scala21318treeseqmap.SourceConfigMapEntryText(config);if !k{return false}
  msg:="Additional prover configuration options are '"+text+"'"
  reporter,k:=w.reporter(v);if !k||reporter==nil{return false}
  report,k:=silver.ScopedSourceNewConfigurationConfirmation(msg);if !k||!w.report(reporter,report){return false}
  logger,k:=w.logger(v);if !k||logger==nil||!w.info(logger,msg){return false}
  reader,k:=w.reader(v);if !k||!sourcePreambleEmit(reader,lines,sink,true,w){return false}
 }
 if !sourceAllProversComment(sink,func()(string,bool){return "\n; /preamble.smt2",true},w.comments){return false}
 reader,k=w.reader(v);return k&&sourcePreambleEmitResource(reader,"/preamble.smt2",sink,false,w)
}
