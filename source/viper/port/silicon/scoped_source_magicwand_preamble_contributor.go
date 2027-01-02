// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMagicWandPreambleOwner struct{
 self *MagicWandSnapFunctionsContributor
 reader *SMTLib2PreambleReader
 fileDeclarations string
 setModule *sourceInsertionOrderedSortModuleWitness
 special *sourceSpecialSortModuleWitness
 factories *sourceSelectedFactoryWitness
 sorts *sourceInsertionOrderedSortSet
 declarations sourcewriterlist.List[string]
}
func sourceNewMagicWandPreambleContributor(reader *SMTLib2PreambleReader,setModule *sourceInsertionOrderedSortModuleWitness,special *sourceSpecialSortModuleWitness,factories *sourceSelectedFactoryWitness)(*MagicWandSnapFunctionsContributor,bool){
 if reader==nil||!reader.sourcePreamble.known(reader)||setModule==nil||special==nil||factories==nil{return nil,false}
 x:=&MagicWandSnapFunctionsContributor{preambleReader:reader};x.InitSelf(x)
 o:=&sourceMagicWandPreambleOwner{self:x,reader:reader,fileDeclarations:"/magic_wand_snap_functions_declarations.smt2",setModule:setModule,special:special,factories:factories}
 var k bool;o.sorts,k=sourceInsertionOrderedSortEmpty(setModule);if !k{return nil,false};o.declarations=sourcewriterlist.Nil[string]();x.sourceMagicWandPreamble=o;return x,sourceMagicWandPreambleKnown(x)
}
func sourceMagicWandPreambleKnown(x *MagicWandSnapFunctionsContributor)bool{
 if x==nil||x.Self()!=x||x.sourceMagicWandPreamble==nil{return false}
 o:=x.sourceMagicWandPreamble;return o.self==x&&o.reader!=nil&&x.preambleReader==o.reader&&o.reader.sourcePreamble.known(o.reader)&&o.fileDeclarations=="/magic_wand_snap_functions_declarations.smt2"&&o.setModule!=nil&&o.special!=nil&&o.factories!=nil&&sourceInsertionOrderedSortSetKnown(o.sorts)&&o.declarations.Known()&&x.collectedSorts==nil&&x.collectedFunctionDecls==nil
}
func(x *MagicWandSnapFunctionsContributor)requireOrdinaryMagicWandPreamble(){if x.sourceMagicWandPreamble!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source MagicWand preamble native entry held"})}}
func sourceMagicWandPreambleAnalyze(x *MagicWandSnapFunctionsContributor,program *silver.Program)bool{
 if !sourceMagicWandPreambleKnown(x){return false};yes,k:=silver.ScopedSourceSiliconMagicWandExists(program);if !k{return false};if !yes{return true}
 o:=x.sourceMagicWandPreamble
 // Original InsertionOrderedSet module receiver before actual sort singleton.
 empty,k:=sourceInsertionOrderedSortEmpty(o.setModule);if !k{return false}
 sort,k:=sourceSpecialSort("MagicWandSnapFunction",o.special);if !k{return false};sorts,k:=empty.incl(sort);if !k{return false};o.sorts=sorts
 lines,k:=sourcePreambleRead(o.reader,o.fileDeclarations,o.reader.sourcePreamble);if !k{return false};o.declarations=lines;return true
}
func sourceMagicWandPreambleSorts(x *MagicWandSnapFunctionsContributor)(sourceMainSortIterable,bool){
 if !sourceMagicWandPreambleKnown(x){return sourceMainSortIterable{},false}
 return sourceMainSortIterable{insertion:x.sourceMagicWandPreamble.sorts},true
}
func sourceMagicWandPreambleDeclareSorts(x *MagicWandSnapFunctionsContributor,sink AllProvers,w *sourceSortWrapperEmitEffects)bool{
 if !sourceMagicWandPreambleKnown(x){return false};ss,k:=sourceMagicWandPreambleSorts(x);if !k{return false}
 return ss.insertion.foreach(func(sort Sort)bool{
  f:=x.sourceMagicWandPreamble.factories;if !sourceSelectedFactoryModule(SortDeclObj,f){return false};decl,k:=sourceSortDeclApply(SortDeclObj,sort,f);return k&&sourceAllProversDeclare(sink,decl,w)
 })
}
func sourceMagicWandPreambleDeclareSymbols(x *MagicWandSnapFunctionsContributor,sink AllProvers,w *sourceStaticPreambleEffects)bool{
 if !sourceMagicWandPreambleKnown(x){return false}
 // Original single actual varargs Iterable declaration; sink.emit once.
 return sourcePreambleEmit(x.sourceMagicWandPreamble.reader,x.sourceMagicWandPreamble.declarations,sink,false,w)
}
func sourceMagicWandPreambleReset(x *MagicWandSnapFunctionsContributor)bool{
 if !sourceMagicWandPreambleKnown(x){return false};o:=x.sourceMagicWandPreamble;empty,k:=sourceInsertionOrderedSortEmpty(o.setModule);if !k{return false};o.sorts=empty;o.declarations=sourcewriterlist.Nil[string]();return true
}
