// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PaW independent predicate/wand preamble blocks, actual
// ordered predicate map ++ immutable wand Set map.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourcePaWBlockEffects struct{
 self *sourcePaWBlockEffects;owner *sourceQPPreambleOwner
 analyze *sourcePaWAnalyzeEffects
 blocks *sourceBuiltinOrderedWitness[*sourceQPPreambleBlock]
 keys *scalachamp.Ops[*sourceQPPreambleBlock]
 disableISCTriggers func(*Config)(bool,bool)
 mapModule func()bool
 literal func(string)(sourceWrapperText,bool)
 predicateName func(*silver.Predicate,string)(sourceWrapperText,bool)
 wandName func(*MagicWandIdentifier,string)(sourceWrapperText,bool)
 converted func(*TermToSMTLib2Converter,Sort,string)(sourceWrapperText,bool)
 latin1 func(string)(bool,bool)
}
func sourcePaWInstallBlockLaw(w *sourcePaWBlockEffects)bool{
 if w==nil||w.self!=w||w.keys!=nil{return false}
 keys,k:=scalachamp.NewOps(sourceFVFBlockHash,sourceFVFBlockEqual,func(a,b *sourceQPPreambleBlock)(bool,bool){return a==b,sourceFVFBlockKnown(a)&&sourceFVFBlockKnown(b)});if !k||!sourceBuiltinInstallKeyLaw(w.blocks,keys,sourceFVFBlockKnown){return false};w.keys=keys;return true
}
func(w *sourcePaWBlockEffects)known(x *DefaultPredicateAndWandSnapFunctionsContributor,p *silver.Program)bool{
 return x!=nil&&w!=nil&&w.self==w&&w.analyze.known(x,p)&&w.owner==x.sourceQP&&w.blocks.known()&&w.keys!=nil&&w.blocks.keys==w.keys&&w.disableISCTriggers!=nil&&w.mapModule!=nil&&w.literal!=nil&&w.predicateName!=nil&&w.wandName!=nil&&w.converted!=nil&&w.latin1!=nil
}
func sourcePaWLiteral(w *sourcePaWBlockEffects,text string)(sourceWrapperText,bool){s,k:=w.literal(text);return s,k&&s.known()&&s.text==text}
func sourcePaWReadBlock(w *sourcePaWBlockEffects,template string,id sourceWrapperText,sort Sort)(sourcewriterlist.List[string],bool){
 var no sourcewriterlist.List[string]
 if !id.known()||!sourceSortKnown(sort)||!w.mapModule(){return no,false}
 key,k:=sourcePaWLiteral(w,"$PRD$");if !k{return no,false};a,k:=sourceWrapperPair(key,id);if !k{return no,false}
 key,k=sourcePaWLiteral(w,"$S$");if !k{return no,false}
 converter:=w.owner.term;text,k:=sourceSMTConvertSort(converter,sort,false);if !k{return no,false}
 v,k:=w.converted(converter,sort,text);if !k||!v.known()||v.text!=text{return no,false};b,k:=sourceWrapperPair(key,v);if !k{return no,false}
 substitutions,k:=scala21318treeseqmap.SourceConfigLiteralMap(a,b);if !k{return no,false}
 lines,k:=sourcePreambleReadParametric(w.owner.reader,template,substitutions,w.latin1);if !k{return no,false}
 // Retained actual complete lines. Comment interpolation and original
 // fresh Tuple2 occur independently in caller, after read completion.
 return lines,true
}
func sourcePaWGenerate(x *DefaultPredicateAndWandSnapFunctionsContributor,p *silver.Program,w *sourcePaWBlockEffects,axioms bool)(*sourceBuiltinOrderedSet[*sourceQPPreambleBlock],bool){
 if !w.known(x,p)||!w.owner.wandIdsKnown||!w.owner.wandIds.Valid(){return nil,false};o:=w.owner
 template:="/predicate_snap_functions_declarations.smt2"
 if axioms{disable,k:=w.disableISCTriggers(o.config);if !k{return nil,false};template="/predicate_snap_functions_axioms.smt2";if disable{template="/predicate_snap_functions_axioms_no_triggers.smt2"}}
 pred,k:=sourceBuiltinOrderedMap(o.predicates,w.blocks,func(p *silver.Predicate)(*sourceQPPreambleBlock,bool){
  snap,k:=sourcePredicateSnapGet(o.snap,p,w.analyze.snap);if !k{return nil,false};sort:=snap.sort
  name,k:=silver.ScopedSourceSiliconPredicateSnapName(p);if !k{return nil,false};id,k:=w.predicateName(p,name);if !k||!id.known()||id.text!=name{return nil,false}
  lines,k:=sourcePaWReadBlock(w,template,id,sort);if !k{return nil,false}
  text,k:=sourceSortString(sort);if !k{return nil,false};pair:=&sourceQPPreambleBlock{comment:template+" ["+name+": "+text+"]",lines:lines};return pair,sourceFVFBlockKnown(pair)
 });if !k{return nil,false}
 wands,k:=scalachamp.SourceSetMapActual(o.wandIds,w.keys,func(wand *MagicWandIdentifier)(*sourceQPPreambleBlock,bool){
  sort,k:=sourceSpecialSort("MagicWandSnapFunction",w.analyze.special);if !k{return nil,false}
  name,k:=sourceMagicWandIdentifierString(wand);if !k{return nil,false};id,k:=w.wandName(wand,name);if !k||!id.known()||id.text!=name{return nil,false}
  lines,k:=sourcePaWReadBlock(w,template,id,sort);if !k{return nil,false}
  // Original declaration comment uses independent ghostFreeWand
  // occurrence, while axioms use captured id. Actual inherited
  // Exp.toString Lazy before sort String conversion.
  commentName:=name
  if !axioms{raw:=wand.GhostFreeWand();commentName,k=silver.ScopedSourceMagicWandString(raw);if !k{return nil,false}}
  text,k:=sourceSortString(sort);if !k{return nil,false};pair:=&sourceQPPreambleBlock{comment:template+" ["+commentName+": "+text+"]",lines:lines};return pair,sourceFVFBlockKnown(pair)
 });if !k{return nil,false}
 // Original ordered left receiver then actual immutable right iterator.
 it,k:=scalachamp.NewSourceSetIterator(wands);if !k{return nil,false}
 for{more,k:=it.HasNext();if !k{return nil,false};if !more{return pred,true};block,k:=it.Next();if !k{return nil,false};pred,k=pred.incl(block);if !k{return nil,false}}
}
func sourcePaWAnalyze(x *DefaultPredicateAndWandSnapFunctionsContributor,p *silver.Program,w *sourcePaWBlockEffects)bool{
 if !w.known(x,p)||!sourcePaWAnalyzeFieldsAndSorts(x,p,w.analyze){return false}
 decl,k:=sourcePaWGenerate(x,p,w,false);if !k{return false};x.sourceQP.generatedDeclarations=decl
 ax,k:=sourcePaWGenerate(x,p,w,true);if !k{return false};x.sourceQP.generatedAxioms=ax
 return true
}
