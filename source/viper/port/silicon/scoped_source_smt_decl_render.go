// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original TermToSMTLib2Converter.render(Decl) selected actual source.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver")
type sourceSMTDeclRenderEffects struct{self *sourceSMTDeclRenderEffects;converter *TermToSMTLib2Converter;factories *sourceSelectedFactoryWitness;wrappers *sourceSortWrapperModuleWitness}
func(w *sourceSMTDeclRenderEffects)known(x *TermToSMTLib2Converter)bool{return w!=nil&&w.self==w&&w.converter==x&&sourceSMTTermConverterKnown(x)&&x.sourceSMT.sortRender!=nil&&w.factories.known()&&w.wrappers.known()}
func sourceSMTBindDeclRender(x *TermToSMTLib2Converter,w *sourceSMTDeclRenderEffects)bool{if !w.known(x)||x.sourceSMT.declRender!=nil{return false};x.sourceSMT.declRender=w;return true}
func sourceSMTSpacedText(left *silver.SourcePrettyDoc,right string)(*silver.SourcePrettyDoc,bool){r,k:=sourceSMTDocText(right);if !k{return nil,false};return silver.ScopedSourcePrettySpaced(left,r)}
func sourceSMTRenderDecl(x *TermToSMTLib2Converter,decl Decl,w *sourceSMTDeclRenderEffects)(*silver.SourcePrettyDoc,bool){
 if !w.known(x)||x.sourceSMT.declRender!=w{return nil,false};sorts:=x.sourceSMT.sortRender
 switch d:=decl.(type){
 case *SortDecl:
  if !sourceSortDeclKnown(d)||!sourceSelectedFactoryModule(SortDeclObj,w.factories){return nil,false};extracted:=sourceoption.Some(d.sourceSortDecl.sort);sort:=extracted.Get()
  doc,k:=sourceSMTDocText("declare-sort");if !k{return nil,false};render,k:=sourceSMTDoRenderSort(x,sort,false,sorts);if !k{return nil,false};doc,k=silver.ScopedSourcePrettySpaced(doc,render);if !k{return nil,false};doc,k=sourceSMTSpacedText(doc,"0");if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
 case *FunctionDecl:
  if !sourceFunctionDeclKnown(d)||!sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return nil,false};extracted:=sourceoption.Some(d.sourceFunctionDecl.function);f:=extracted.Get()
  idDoc,k:=sourceSMTRenderIdentifier(x,f.Id(),true);if !k{return nil,false}
  family,k:=sourceFunctionArgumentOwner(f);if !k{return nil,false}
  // Original complete argSorts.map(render) before resultSort render.
  var args sourcewriterlist.List[*silver.SourcePrettyDoc];var vector sourcewritervec.SourceWriterEffectVector[*silver.SourcePrettyDoc]
  render:=func(s Sort)(*silver.SourcePrettyDoc,bool){return sourceSMTDoRenderSort(x,s,false,sorts)}
  if family.args.Known(){args,k=sourcewriterlist.MapQualified(family.args,render)}else{vector,k=sourcewritervec.Map(family.vector,render)};if !k{return nil,false}
  result,k:=sourceSMTDoRenderSort(x,f.ResultSort(),false,sorts);if !k{return nil,false}
  if args.Known()&&args.IsEmpty()||vector.Known()&&vector.Len()==0{
   doc,k:=sourceSMTDocText("declare-const");if !k{return nil,false};doc,k=sourceSMTSpacedText(doc,idDoc);if !k{return nil,false};doc,k=silver.ScopedSourcePrettySpaced(doc,result);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
  }
  doc,k:=sourceSMTDocText("declare-fun");if !k{return nil,false};doc,k=sourceSMTSpacedText(doc,idDoc);if !k{return nil,false}
  var argsDoc *silver.SourcePrettyDoc;if args.Known(){argsDoc,k=silver.ScopedSourcePrettySSepSpace(args)}else{argsDoc,k=silver.ScopedSourcePrettySSepSpaceVector(vector)};if !k{return nil,false};argsDoc,k=silver.ScopedSourcePrettyParens(argsDoc);if !k{return nil,false};doc,k=silver.ScopedSourcePrettySpaced(doc,argsDoc);if !k{return nil,false};doc,k=silver.ScopedSourcePrettySpaced(doc,result);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
 case *SortWrapperDecl:
  if !sourceSortWrapperDeclKnown(d){return nil,false};_,k:=sourceSortWrapperModule(w.wrappers);if !k{return nil,false};extracted:=sourceoption.Some(d.sourceWrapper.members);pair:=extracted.Get();from,to:=pair.from,pair.to
  id:=d.Id()
  // Original FunctionDecl receiver before Fun module and its singleton
  // argument Seq/tuple; actual declaration then recursive render.
  if !sourceSelectedFactoryModule(FunctionDeclObj,w.factories)||!sourceSelectedFactoryModule(FunObj,w.factories){return nil,false}
  f,k:=sourceFunApplyOne(FunObj,id,from,to,w.factories);if !k{return nil,false};function,k:=sourceFunctionDeclApply(FunctionDeclObj,f,w.factories);if !k{return nil,false};return sourceSMTRenderDecl(x,function,w)
 }
 return nil,false // MacroDecl held
}
func sourceSMTConvertDecl(x *TermToSMTLib2Converter,d Decl)(string,bool){
 if !sourceSMTTermConverterKnown(x)||x.sourceSMT.declRender==nil{return "",false};width:=x.sourceSMT.width;doc,k:=sourceSMTRenderDecl(x,d,x.sourceSMT.declRender);if !k{return "",false};return silver.ScopedSourcePrettyLayout(width,doc)
}
