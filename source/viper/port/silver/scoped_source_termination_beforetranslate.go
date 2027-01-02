// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala155–205 selected source collection
// order and no imported domains branch. Actual warning formatter and
// imported PAstProvider callbacks remain held.
package silver
import("strings";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationClauseTypes(owner *sourceDefaultPluginOwner)(scalachamp.Set[PType],bool,bool){
 var no scalachamp.Set[PType]
 usesPredicate:=false
 // Original strict outer List.flatMap, each tuple independently
 // demands toSeq and completes inner flatMap Option before outer builder.
 types,known:=sourcewriterlist.FlatMapSeq(owner.decreases,func(d PDecreasesClause)(sourcewriterlist.List[PType],sourcewritervec.SourceWriterEffectVector[PType],bool){
  var noV sourcewritervec.SourceWriterEffectVector[PType]
  f,known:=sourcePDecreasesFields(d);if !known{return sourcewriterlist.List[PType]{},noV,false}
  if _,ok:=d.(*PDecreasesTuple);!ok{return sourcewriterlist.Nil[PType](),noV,true}
  exprs,known:=sourcePDelimitedToSeq(f.tuple);if !known{return sourcewriterlist.List[PType]{},noV,false}
  types,known:=sourcewriterlist.FlatMapOption(exprs,func(e PExp)sourceoption.Option[PType]{
   if p,ok:=e.(*PPredicateInstance);ok{
    if _,known:=sourcePPredicateInstanceFields(p);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source predicate decreases type"})}
    usesPredicate=true;return sourceoption.None[PType]()
   }
   return sourceoption.Some(e.Typ())
  })
  return types,noV,known
 });if !known{return no,false,false}
 ops,known:=scalachamp.NewOps(sourceParserSubLeafHash,sourceParserSelectedTypeEqual,func(a,b PType)(bool,bool){return a==b,sourceParserSubLeafKnown(a)&&sourceParserSubLeafKnown(b)});if !known{return no,false,false}
 builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return no,false,false}
 if !sourcewriterlist.Forall(types,builder.Add){return no,false,false}
 return builder.Result(),usesPredicate,true
}
func sourceTerminationPresentDomains(input *PProgram)(scalachamp.Set[string],*scalachamp.Ops[string],bool){
 o,known:=sourcePProgramFields(input);if !known{return scalachamp.Set[string]{},nil,false}
 names,known:=sourcewriterlist.MapQualified(o.domains,func(d *PDomain)(string,bool){if _,known:=sourcePDomainFields(d);!known{return "",false};return d.Idndef().Name(),true});if !known{return scalachamp.Set[string]{},nil,false}
 ops,known:=sourceDeclarationMapKeys();if !known{return scalachamp.Set[string]{},nil,false}
 builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return scalachamp.Set[string]{},nil,false}
 if !sourcewriterlist.Forall(names,builder.Add){return scalachamp.Set[string]{},nil,false}
 return builder.Result(),ops,true
}
func sourceTerminationTypeImport(t PType,present scalachamp.Set[string])(sourceoption.Option[string],bool){
 no:=sourceoption.None[string]()
 // Original stable primitive cases with guards; a matched type whose
 // guard is false continues to subsequent cases and the default.
 same,known:=sourceParserSelectedTypeEqual(TypeHelper.Int(),t);if !known{return no,false}
 if same{found,known:=present.Contains("IntWellFoundedOrder");if !known{return no,false};if !found{return sourceoption.Some("import <decreases/int.vpr>"),true}}
 same,known=sourceParserSelectedTypeEqual(TypeHelper.Ref(),t);if !known{return no,false}
 if same{found,known:=present.Contains("RefWellFoundedOrder");if !known{return no,false};if !found{return sourceoption.Some("import <decreases/ref.vpr>"),true}}
 same,known=sourceParserSelectedTypeEqual(TypeHelper.Bool(),t);if !known{return no,false}
 if same{found,known:=present.Contains("BoolWellFoundedOrder");if !known{return no,false};if !found{return sourceoption.Some("import <decreases/bool.vpr>"),true}}
 same,known=sourceParserSelectedTypeEqual(TypeHelper.Perm(),t);if !known{return no,false}
 if same{
  found,known:=present.Contains("RationalWellFoundedOrder");if !known{return no,false}
  if !found{
   found,known=present.Contains("PermWellFoundedOrder");if !known{return no,false}
   if !found{return sourceoption.Some("import <decreases/perm.vpr>"),true}
  }
 }
 var domain,statement string
 switch t.(type){
 case *PMultisetType:domain,statement="MultiSetWellFoundedOrder","import <decreases/multiset.vpr>"
 case *PSeqType:domain,statement="SeqWellFoundedOrder","import <decreases/seq.vpr>"
 case *PSetType:domain,statement="SetWellFoundedOrder","import <decreases/set.vpr>"
 }
 if domain!=""{found,known:=present.Contains(domain);if !known{return no,false};if !found{return sourceoption.Some(statement),true}}
 found,known:=present.Contains("WellFoundedOrder");if !known{return no,false}
 if !found{return sourceoption.Some("import <decreases/declaration.vpr>"),true}
 return no,true
}
func sourceTerminationBeforeTranslate(x *TerminationPlugin,input *PProgram)(*PProgram,bool){
 owner,known:=sourceDefaultPluginFields(x);if !known{return nil,false}
 // Initial config is actual null, original deactivated false.
 types,usesPredicate,known:=sourceTerminationClauseTypes(owner);if !known{return nil,false}
 present,ops,known:=sourceTerminationPresentDomains(input);if !known{return nil,false}
 program,known:=sourcePProgramFields(input);if !known{return nil,false}
 if !sourcewriterlist.Forall(program.domains,func(d *PDomain)bool{
  name:=d.Idndef().Name()
  wf:=sourceoption.None[string]()
  if strings.HasSuffix(name,"WellFoundedOrder"){wf=sourceoption.Some(name[:len(name)-16])}
  axioms,known:=sourcePDomainAxioms(d);if !known{return false}
  wrong,known:=sourcewriterlist.FlatMapSeq(axioms,func(a *PAxiom)(sourcewriterlist.List[PType],sourcewritervec.SourceWriterEffectVector[PType],bool){
   values,known:=sourceTerminationUnexpectedAxiom(a,wf);return values,sourcewritervec.SourceWriterEffectVector[PType]{},known
  });if !known{return false}
  // Original reporter is captured before constructing the warning
  // message; selected nonempty original Pretty/String formatter held.
  reporter:=owner.reporter
  warnings,known:=sourcewriterlist.MapQualified(wrong,func(PType)(*TypecheckerWarning,bool){return nil,false})
  if !known||reporter==nil{return false}
  message,known:=newSourceFrontendTypeWarnings(warnings);if !known{return false}
  reporter.Report(message)
  return true
 }){return nil,false}
 predImport:=sourceoption.None[string]()
 if usesPredicate{
  exists,known:=present.Contains("PredicateInstancesWellFoundedOrder");if !known{return nil,false}
  if !exists{predImport=sourceoption.Some("import <decreases/predicate_instance.vpr>")}
 }
 // Actual Set.flatMap uses source receiver factory; each callback
 // produces original Option[String] IterableOnce, no List conversion.
 builder,known:=scalachamp.NewBuilder(ops,types.Factory());if !known{return nil,false}
 if !types.Each(func(t PType)bool{
  item,known:=sourceTerminationTypeImport(t,present);if !known{return false}
  if item.IsEmpty(){return true};return builder.Add(item.Get())
 }){return nil,false}
 imports:=builder.Result()
 predBuilder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return nil,false}
 if predImport.IsDefined()&&!predBuilder.Add(predImport.Get()){return nil,false}
 imports,_,known=scalachamp.Concat(imports,predBuilder.Result());if !known{return nil,false}
 if imports.Len()!=0{
  // Original importStmts.mkString before actual nested PAstProvider
  // singleton demand and original generateViperPAst callback.
  var out strings.Builder;first:=true
  if !imports.Each(func(s string)bool{if !first{out.WriteString("\n")};first=false;out.WriteString(s);return true}){return nil,false}
  code:=out.String()
  provider,known:=x.sourcePAstProvider();if !known{return nil,false}
  imported,known:=provider.sourceGenerateViperPAst(code);if !known||imported.IsEmpty(){return nil,false} // original get failure held
  // Original separate complete filterMembers on imported program.
  importPProgram:=sourcePProgramFilter(imported.Get(),func(m PMember)bool{_,domain:=m.(*PDomain);return domain})
  // Original independent complete filterMembers on input.
  inputFiltered:=sourcePProgramFilter(input,func(m PMember)bool{
   d,domain:=m.(*PDomain)
   if !domain{return true}
   if _,known:=sourcePDomainFields(d);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source termination input filter domain"})}
   return d.Idndef().Name()!="WellFoundedOrder"
  })
  filtered,known:=sourcePProgramFields(inputFiltered);if !known{return nil,false}
  newImported:=sourcewriterlist.AppendOne(filtered.imported,importPProgram)
  members:=filtered.members
  original,known:=sourcePProgramFields(input);if !known{return nil,false}
  // Actual original input metadata, not inputFiltered or imported.
  merged:=newSourcePProgram(newImported,members,input.Pos(),original.localErrors,input.offsets,input.rawProgram,original.sourceOffsets)
  return merged,true // original super.beforeTranslate identity
 }
 return input,true // Original super.beforeTranslate identity.
}
