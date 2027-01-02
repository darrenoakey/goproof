// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original three quantified preamble contributor eager fields.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcearrayseq";"gobra-direct/viper/deps/scalachamp")
type sourceQPPreambleBlock struct{comment string;lines sourcewriterlist.List[string]}
type sourceQPPreambleWitness struct{
 self *sourceQPPreambleWitness
 fields *sourceBuiltinOrderedWitness[*silver.Field]
 predicates *sourceBuiltinOrderedWitness[*silver.Predicate]
 fvf *sourceBuiltinOrderedWitness[*FieldValueFunction]
 heap *sourceBuiltinOrderedWitness[HeapSort]
 sorts *sourceBuiltinOrderedWitness[Sort]
 wands *sourceBuiltinOrderedWitness[*MagicWandIdentifier]
 seqEmpty func()bool
 wrap func(sourcewriterlist.List[*sourceQPPreambleBlock])bool
 untaggedFactory func()bool
}
func(w *sourceQPPreambleWitness)known()bool{return w!=nil&&w.self==w&&w.fields.known()&&w.predicates.known()&&w.fvf.known()&&w.heap.known()&&w.sorts.known()&&w.wands.known()&&w.seqEmpty!=nil&&w.wrap!=nil&&w.untaggedFactory!=nil}
type sourceQPPreambleOwner struct{
 self any;kind string;w *sourceQPPreambleWitness
 reader *SMTLib2PreambleReader;symbol *DefaultSymbolConverterImpl;term *TermToSMTLib2Converter;snap *PredicateSnapGenerator;config *Config
 fields *sourceBuiltinOrderedSet[*silver.Field];predicates *sourceBuiltinOrderedSet[*silver.Predicate]
 fvf *sourceBuiltinOrderedSet[*FieldValueFunction];heap *sourceBuiltinOrderedSet[HeapSort]
 sorts *sourceBuiltinOrderedSet[Sort];wands *sourceBuiltinOrderedSet[*MagicWandIdentifier]
 wandIds scalachamp.Set[*MagicWandIdentifier];wandIdsKnown bool
 wandHeapsRequired bool
 declarations,axioms sourcewriterlist.List[*sourceQPPreambleBlock]
 generatedDeclarations,generatedAxioms *sourceBuiltinOrderedSet[*sourceQPPreambleBlock]
 symbolsAfterAnalysis,axiomsAfterAnalysis sourcearrayseq.ArraySeq[string]
}
func sourceQPInputsKnown(o *sourceQPPreambleOwner)bool{
 if o==nil||!o.w.known()||o.config==nil||o.reader==nil||!o.reader.sourcePreamble.known(o.reader)||!sourceSMTTermConverterKnown(o.term){return false}
 if o.kind=="paw"{_,k:=sourcePredicateSnapFields(o.snap);return k&&o.symbol==nil}
 return o.snap==nil&&o.symbol!=nil&&o.symbol.Self()==o.symbol&&o.symbol.sourceConverter!=nil&&o.symbol.sourceConverter.self==o.symbol
}
func sourceQPPreambleExtractEmpty(list sourcewriterlist.List[*sourceQPPreambleBlock],w *sourceQPPreambleWitness)(sourcearrayseq.ArraySeq[string],bool){
 if !w.known()||!list.Known()||!list.IsEmpty(){return sourcearrayseq.ArraySeq[string]{},false}
 // Original positive single reference varargs, flatten first then
 // independent strict flatMap(_._2). Empty List produces no block.
 outer,k:=sourcearrayseq.WrapSourceRefOne(list,w.wrap);if !k{return sourcearrayseq.ArraySeq[string]{},false}
 blocks,k:=sourcearrayseq.FlatMapListStrict(outer,w.untaggedFactory,func(x sourcewriterlist.List[*sourceQPPreambleBlock])(sourcewriterlist.List[*sourceQPPreambleBlock],bool){return x,x.Known()});if !k{return sourcearrayseq.ArraySeq[string]{},false}
 return sourcearrayseq.FlatMapListStrict(blocks,w.untaggedFactory,func(p *sourceQPPreambleBlock)(sourcewriterlist.List[string],bool){if p==nil{return sourcewriterlist.List[string]{},false};return p.lines,p.lines.Known()})
}
func sourceQPInitializeFields(o *sourceQPPreambleOwner)bool{
 if !sourceQPInputsKnown(o){return false};w:=o.w;var k bool
 switch o.kind{
 case "fvf":
  o.fields,k=sourceBuiltinOrderedEmpty(w.fields);if !k{return false}
  o.fvf,k=sourceBuiltinOrderedEmpty(w.fvf);if !k{return false}
 case "mask":
  o.fields,k=sourceBuiltinOrderedEmpty(w.fields);if !k{return false}
  o.predicates,k=sourceBuiltinOrderedEmpty(w.predicates);if !k{return false}
  o.heap,k=sourceBuiltinOrderedEmpty(w.heap);if !k{return false}
  o.sorts,k=sourceBuiltinOrderedEmpty(w.sorts);if !k{return false}
 case "paw":
  o.predicates,k=sourceBuiltinOrderedEmpty(w.predicates);if !k{return false}
  o.wands,k=sourceBuiltinOrderedEmpty(w.wands);if !k{return false};o.wandIds=scalachamp.Set[*MagicWandIdentifier]{};o.wandIdsKnown=false
  o.sorts,k=sourceBuiltinOrderedEmpty(w.sorts);if !k{return false}
 default:return false
 }
 if !w.seqEmpty(){return false};o.declarations=sourcewriterlist.Nil[*sourceQPPreambleBlock]();o.generatedDeclarations=nil
 if !w.seqEmpty(){return false};o.axioms=sourcewriterlist.Nil[*sourceQPPreambleBlock]();o.generatedAxioms=nil
 return true
}
func sourceQPInitialExtract(o *sourceQPPreambleOwner)bool{
 var k bool
 o.symbolsAfterAnalysis,k=sourceQPPreambleExtractEmpty(o.declarations,o.w);if !k{return false}
 o.axiomsAfterAnalysis,k=sourceQPPreambleExtractEmpty(o.axioms,o.w);return k
}
func sourceNewFieldValueFunctionsContributor(r *SMTLib2PreambleReader,s *DefaultSymbolConverterImpl,t *TermToSMTLib2Converter,c *Config,w *sourceQPPreambleWitness)(*DefaultFieldValueFunctionsContributor,bool){
 x:=&DefaultFieldValueFunctionsContributor{preambleReader:r,symbolConverter:s,termConverter:t,config:c};x.InitSelf(x)
 o:=&sourceQPPreambleOwner{self:x,kind:"fvf",w:w,reader:r,symbol:s,term:t,config:c}
 if !sourceQPInitializeFields(o)||!sourceQPInitialExtract(o){return nil,false};x.sourceQP=o;return x,sourceQPPreambleKnown(x,o)
}
func sourceNewMaskHeapFunctionsContributor(r *SMTLib2PreambleReader,s *DefaultSymbolConverterImpl,t *TermToSMTLib2Converter,c *Config,w *sourceQPPreambleWitness)(*MaskHeapFunctionsContributor,bool){
 x:=&MaskHeapFunctionsContributor{preambleReader:r,symbolConverter:s,termConverter:t,config:c};x.InitSelf(x)
 o:=&sourceQPPreambleOwner{self:x,kind:"mask",w:w,reader:r,symbol:s,term:t,config:c,wandHeapsRequired:false}
 if !sourceQPInitializeFields(o)||!sourceQPInitialExtract(o){return nil,false};x.sourceQP=o;return x,sourceQPPreambleKnown(x,o)
}
func sourceNewPredicateAndWandSnapFunctionsContributor(r *SMTLib2PreambleReader,t *TermToSMTLib2Converter,snap *PredicateSnapGenerator,c *Config,w *sourceQPPreambleWitness)(*DefaultPredicateAndWandSnapFunctionsContributor,bool){
 x:=&DefaultPredicateAndWandSnapFunctionsContributor{preambleReader:r,termConverter:t,predicateSnapGenerator:snap,config:c};x.InitSelf(x)
 o:=&sourceQPPreambleOwner{self:x,kind:"paw",w:w,reader:r,term:t,snap:snap,config:c}
 if !sourceQPInitializeFields(o)||!sourceQPInitialExtract(o){return nil,false};x.sourceQP=o;return x,sourceQPPreambleKnown(x,o)
}
func sourceQPPreambleKnown(x any,o *sourceQPPreambleOwner)bool{
 if !sourceQPInputsKnown(o)||o.self!=x||!o.declarations.Known()||!o.axioms.Known()||!o.symbolsAfterAnalysis.Known()||!o.axiomsAfterAnalysis.Known(){return false}
 switch a:=x.(type){
 case *DefaultFieldValueFunctionsContributor:return o.kind=="fvf"&&a.Self()==a&&a.sourceQP==o&&a.preambleReader==o.reader&&a.symbolConverter==o.symbol&&a.termConverter==o.term&&a.config==o.config&&o.fields.known()&&o.fvf.known()
 case *MaskHeapFunctionsContributor:return o.kind=="mask"&&a.Self()==a&&a.sourceQP==o&&a.preambleReader==o.reader&&a.symbolConverter==o.symbol&&a.termConverter==o.term&&a.config==o.config&&o.fields.known()&&o.predicates.known()&&o.heap.known()&&o.sorts.known()
 case *DefaultPredicateAndWandSnapFunctionsContributor:return o.kind=="paw"&&a.Self()==a&&a.sourceQP==o&&a.preambleReader==o.reader&&a.termConverter==o.term&&a.predicateSnapGenerator==o.snap&&a.config==o.config&&o.predicates.known()&&o.wands.known()&&o.sorts.known()
 }
 return false
}
func sourceQPPreambleReset(x any,o *sourceQPPreambleOwner)bool{if !sourceQPPreambleKnown(x,o)||!sourceQPInitializeFields(o){return false};if o.kind=="mask"{o.wandHeapsRequired=false};return true}
