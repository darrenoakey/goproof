// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original DefaultMainVerifier.emitSortWrappers selected source List.
package silicon
import("strings";"strconv";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceWrapperText struct{text string;occurrence scala21318treeseqmap.SourceTreeSeqKey}
func(t sourceWrapperText)known()bool{return scala21318treeseqmap.SourceTreeSeqKeyMatches(t.occurrence,t.text)}
type sourceSortWrapperEmitEffects struct{
 self *sourceSortWrapperEmitEffects;verifier DefaultMainVerifier
 preamble *sourceStaticPreambleEffects
 module *sourceSortWrapperModuleWitness
 sortModules *sourceAtomicSortModuleWitness
 declare func(ProverLike,Decl)bool
 termConverter func(DefaultMainVerifier)(*TermToSMTLib2Converter,bool)
 sanitized,convert func(*TermToSMTLib2Converter,Sort)(sourceWrapperText,bool)
 mapModule func()bool
 literal func(string)(sourceWrapperText,bool)
 temporary func(int32)(sourceWrapperText,bool)
 latin1 func(string)(bool,bool)
}
func(w *sourceSortWrapperEmitEffects)known(v DefaultMainVerifier)bool{return w!=nil&&w.self==w&&v!=nil&&w.verifier==v&&w.preamble.known(v)&&w.module.known()&&w.sortModules!=nil&&w.sortModules.self==w.sortModules&&w.sortModules.access!=nil&&w.declare!=nil&&w.termConverter!=nil&&w.sanitized!=nil&&w.convert!=nil&&w.mapModule!=nil&&w.literal!=nil&&w.temporary!=nil&&w.latin1!=nil}
func sourceAllProversDeclare(sink AllProvers,decl Decl,w *sourceSortWrapperEmitEffects)bool{
 p,k:=sink.(*DefaultAllProversT);if !k||p==nil||p.Self()!=p||!w.known(p.mainVerifier)||decl==nil{return false}
 c:=w.preamble.comments;d,k:=c.decider(p.mainVerifier);if !k||d==nil{return false};prover,k:=c.prover(d);if !k||prover==nil||!w.declare(prover,decl){return false}
 manager,k:=c.poolManager(p.mainVerifier);if !k||manager==nil{return false};pooled,k:=c.pooled(manager);return k&&pooled!=nil&&w.declare(pooled,decl)
}
func sourceWrapperLiteral(w *sourceSortWrapperEmitEffects,text string)(sourceWrapperText,bool){v,k:=w.literal(text);return v,k&&v.known()&&v.text==text}
func sourceWrapperTemporary(w *sourceSortWrapperEmitEffects,i int32)(sourceWrapperText,bool){v,k:=w.temporary(i);return v,k&&v.known()&&v.text=="$T"+strconv.FormatInt(int64(i),10)+"$"}
func sourceWrapperPair(a,b sourceWrapperText)(*scala21318treeseqmap.ConfigPair,bool){return scala21318treeseqmap.SourceConfigPairFromWitness(a.occurrence,b.occurrence,a.text,b.text)}
func sourceEmitSortWrappers(v DefaultMainVerifier,sorts sourcewriterlist.List[Sort],sink AllProvers,w *sourceSortWrapperEmitEffects)bool{
 if !w.known(v)||!sorts.Known(){return false};if sorts.IsEmpty(){return true}
 if !sourceAllProversComment(sink,func()(string,bool){return "Declaring additional sort wrappers",true},w.preamble.comments){return false}
 return sourcewriterlist.Forall(sorts,func(sort Sort)bool{return sourceEmitOneSortWrapper(v,sort,sink,w)})
}
func sourceEmitOneSortWrapper(v DefaultMainVerifier,sort Sort,sink AllProvers,w *sourceSortWrapperEmitEffects)bool{
  if !sourceSortKnown(sort){return false}
  // Actual original module receiver and independent Snap module demand
  // for each wrapper constructor, then two separate declarations.
  module,k:=sourceSortWrapperModule(w.module);if !k{return false};snap,k:=sourceAtomicSort("Snap",w.sortModules);if !k{return false};to,k:=sourceSortWrapperApply(module,sort,snap,w.module);if !k{return false}
  module,k=sourceSortWrapperModule(w.module);if !k{return false};snap,k=sourceAtomicSort("Snap",w.sortModules);if !k{return false};from,k:=sourceSortWrapperApply(module,snap,sort,w.module);if !k{return false}
  if !sourceAllProversDeclare(sink,to,w)||!sourceAllProversDeclare(sink,from,w){return false}
  converter,k:=w.termConverter(v);if !k||converter==nil{return false};sanitized,k:=w.sanitized(converter,sort);if !k||!sanitized.known(){return false}
  converter,k=w.termConverter(v);if !k||converter==nil{return false};text,k:=w.convert(converter,sort);if !k||!text.known(){return false}
  var reader *SMTLib2PreambleReader;var substitutions *scala21318treeseqmap.ConfigTreeSeqMap
  if strings.Contains(sanitized.text,"$T$"){
   var i int32
   for{temp,k:=sourceWrapperTemporary(w,i);if !k{return false};if !strings.Contains(sanitized.text,temp.text){break};i++}
   // Original preambleReader receiver before actual Map module/arguments.
   reader,k=w.preamble.reader(v);if !k||reader==nil||!w.mapModule(){return false}
   t,k:=sourceWrapperLiteral(w,"$T$");if !k{return false};temporary,k:=sourceWrapperTemporary(w,i);if !k{return false};a,k:=sourceWrapperPair(t,temporary);if !k{return false}
   key,k:=sourceWrapperLiteral(w,"$S$");if !k{return false};b,k:=sourceWrapperPair(key,sanitized);if !k{return false}
   temporary,k=sourceWrapperTemporary(w,i);if !k{return false};c,k:=sourceWrapperPair(temporary,text);if !k{return false}
   substitutions,k=scala21318treeseqmap.SourceConfigLiteralMap(a,b,c);if !k{return false}
  }else{
   reader,k=w.preamble.reader(v);if !k||reader==nil||!w.mapModule(){return false}
   s,k:=sourceWrapperLiteral(w,"$S$");if !k{return false};a,k:=sourceWrapperPair(s,sanitized);if !k{return false}
   t,k:=sourceWrapperLiteral(w,"$T$");if !k{return false};b,k:=sourceWrapperPair(t,text);if !k{return false}
   substitutions,k=scala21318treeseqmap.SourceConfigLiteralMap(a,b);if !k{return false}
  }
  return sourcePreambleEmitParametric(reader,"/sortwrappers.smt2",substitutions,sink,w.latin1,w.preamble)
}
