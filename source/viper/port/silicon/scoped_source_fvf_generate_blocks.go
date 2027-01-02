// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FVF generateFunctionDecls/generateAxioms retained ordered
// set of Tuple2[String,Iterable[String]], selected actual List lines.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFVFBlockEffects struct{
 self *sourceFVFBlockEffects
 owner *sourceQPPreambleOwner
 fields *sourceFVFAnalyzeEffects
 blocks *sourceBuiltinOrderedWitness[*sourceQPPreambleBlock]
 keys *scalachamp.Ops[*sourceQPPreambleBlock]
 disableISCTriggers func(*Config)(bool,bool)
 mapModule func()bool
 literal func(string)(sourceWrapperText,bool)
 fieldName func(*silver.Field,string)(sourceWrapperText,bool)
 converted func(*TermToSMTLib2Converter,Sort,bool,string)(sourceWrapperText,bool)
 latin1 func(string)(bool,bool)
}
func sourceFVFBlockKnown(p *sourceQPPreambleBlock)bool{return p!=nil&&p.lines.Known()}
func sourceFVFBlockHash(p *sourceQPPreambleBlock)(uint32,bool){
 if !sourceFVFBlockKnown(p){return 0,false}
 a,k:=scalavalue.ScalaUTF16StringHash(p.comment);if !k{return 0,false};b,k:=sourcewriterlist.Hash(p.lines,scalavalue.ScalaUTF16StringHash);if !k{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("Tuple2",a,b)
}
func sourceFVFBlockEqual(a,b *sourceQPPreambleBlock)(bool,bool){
 if !sourceFVFBlockKnown(a)||!sourceFVFBlockKnown(b){return false,false};if a==b{return true,true}
 same,k:=silver.SourceCauseStringEqual(a.comment,b.comment);if !k||!same{return same,k};return sourcewriterlist.Equal(a.lines,silver.SourceCauseStringEqual)
}
func sourceFVFInstallBlockLaw(w *sourceFVFBlockEffects)bool{
 if w==nil||w.self!=w||w.keys!=nil{return false}
 ops,k:=scalachamp.NewOps(sourceFVFBlockHash,sourceFVFBlockEqual,func(a,b *sourceQPPreambleBlock)(bool,bool){return a==b,sourceFVFBlockKnown(a)&&sourceFVFBlockKnown(b)});if !k||!sourceBuiltinInstallKeyLaw(w.blocks,ops,sourceFVFBlockKnown){return false};w.keys=ops;return true
}
func(w *sourceFVFBlockEffects)known(x *DefaultFieldValueFunctionsContributor)bool{
 return x!=nil&&w!=nil&&w.self==w&&w.fields.known(x)&&w.owner==x.sourceQP&&w.blocks.known()&&w.keys!=nil&&w.blocks.keys==w.keys&&w.disableISCTriggers!=nil&&w.mapModule!=nil&&w.literal!=nil&&w.fieldName!=nil&&w.converted!=nil&&w.latin1!=nil
}
func sourceFVFLiteral(w *sourceFVFBlockEffects,t string)(sourceWrapperText,bool){s,k:=w.literal(t);return s,k&&s.known()&&s.text==t}
func sourceFVFConvertText(w *sourceFVFBlockEffects,sort Sort,sanitized bool)(sourceWrapperText,bool){
 c:=w.owner.term;t,k:=sourceSMTConvertSort(c,sort,sanitized);if !k{return sourceWrapperText{},false}
 s,k:=w.converted(c,sort,sanitized,t);return s,k&&s.known()&&s.text==t
}
func sourceFVFGenerate(x *DefaultFieldValueFunctionsContributor,w *sourceFVFBlockEffects,axioms bool)(*sourceBuiltinOrderedSet[*sourceQPPreambleBlock],bool){
 if !w.known(x){return nil,false};o:=w.owner
 template:="/field_value_functions_declarations.smt2"
 if axioms{
  disabled,k:=w.disableISCTriggers(o.config);if !k{return nil,false}
  template="/field_value_functions_axioms.smt2";if disabled{template="/field_value_functions_axioms_no_triggers.smt2"}
 }
 // Actual ordered map result family, not List projection.
 return sourceBuiltinOrderedMap(o.fields,w.blocks,func(f *silver.Field)(*sourceQPPreambleBlock,bool){
  if !silver.ScopedSourceSiliconQuantifiedFieldKnown(f){return nil,false}
  c:=o.symbol;sort,k:=sourceSymbolConverterToSort(c,f.Typ(),w.fields.symbol);if !k{return nil,false}
  name:=f.Name();id,k:=w.fieldName(f,name);if !k||!id.known()||id.text!=name{return nil,false}
  if !w.mapModule(){return nil,false}
  key,k:=sourceFVFLiteral(w,"$FLD$");if !k{return nil,false};a,k:=sourceWrapperPair(key,id);if !k{return nil,false}
  key,k=sourceFVFLiteral(w,"$S$");if !k{return nil,false};raw,k:=sourceFVFConvertText(w,sort,false);if !k{return nil,false};b,k:=sourceWrapperPair(key,raw);if !k{return nil,false}
  key,k=sourceFVFLiteral(w,"$T$");if !k{return nil,false};sanitized,k:=sourceFVFConvertText(w,sort,true);if !k{return nil,false};d,k:=sourceWrapperPair(key,sanitized);if !k{return nil,false}
  substitutions,k:=scala21318treeseqmap.SourceConfigLiteralMap(a,b,d);if !k{return nil,false}
  lines,k:=sourcePreambleReadParametric(o.reader,template,substitutions,w.latin1);if !k{return nil,false}
  // StringContext.s converts template/id/actual sort in original
  // order after complete readParametricPreamble; sort String Lazy.
  text,k:=sourceSortString(sort);if !k{return nil,false}
  pair:=&sourceQPPreambleBlock{comment:template+" ["+name+": "+text+"]",lines:lines}
  return pair,sourceFVFBlockKnown(pair)
 })
}
func sourceFVFAnalyze(x *DefaultFieldValueFunctionsContributor,program *silver.Program,w *sourceFVFBlockEffects)bool{
 if !w.known(x)||!sourceFVFAnalyzeFieldsAndSorts(x,program,w.fields){return false}
 o:=x.sourceQP;decl,k:=sourceFVFGenerate(x,w,false);if !k{return false};o.generatedDeclarations=decl
 axioms,k:=sourceFVFGenerate(x,w,true);if !k{return false};o.generatedAxioms=axioms
 // Original eager symbolsAfterAnalysis/axiomsAfterAnalysis vals
 // initialized from empty Seq remain unchanged (not def getters).
 return true
}
