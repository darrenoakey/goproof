// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ParserPluginTemplate.combine and selected actual default
// plugin parser callbacks. Physical Fastparse/regex backing held.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/deps/sourceoption")
func sourceAdtDeclPrefix(x *AdtPlugin,ctx *fastparse.Ctx)(func(*PAnnotationsPosition)PMember,bool,bool){
 o,known:=sourceDefaultPluginFields(x);if !known||ctx==nil{return nil,false,false}
 // Original first parser P(PAdtKeyword); only its actual no-match
 // branch admitted here. Matched original ADT declaration remains
 // technical, never converted to ordinary no-match.
 _,matched:=o.fp.Base().reservedKw(PAdtKeyword)(ctx)
 if matched{return nil,false,false}
 return nil,false,true
}
func sourcePluginParserAlternative[A any](ctx *fastparse.Ctx,left,right *sourceParserExtensionFn[A])(A,bool,bool){
 var no A
 if ctx==nil||!sourceParserExtensionFnKnown(left)||!sourceParserExtensionFnKnown(right){return no,false,false}
 // Original P(left(ctx)|right(ctx)) actual existing alternative
 // parser projection, both callbacks deferred; technical refusal
 // cannot be swallowed as normal parser failure.
 project:=func(ext *sourceParserExtensionFn[A])fastparse.P[A]{
  return func(ctx *fastparse.Ctx)(A,bool){
   v,matched,known:=ext.run(ctx);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin alternative callback"})};return v,matched
  }
 }
 v,matched:=fastparse.Alt(project(left),project(right))(ctx)
 return v,matched,true
}
func sourceNewDefaultPluginParserBindings(regex func(string,string)(sourceoption.Option[string],bool))(*sourcePluginParserBindings,bool){
 if regex==nil{return nil,false}
 x:=&sourcePluginParserBindings{
  adtDecl:sourceAdtDeclPrefix,
  decreases:sourceTerminationDecreasesCallback,
  refute:sourceRefuteParserCallback,
  predicateInstance:sourcePredicateInstanceParserCallback,
  altDecl:sourcePluginParserAlternative[func(*PAnnotationsPosition)PMember],
  altSpec:sourcePluginParserAlternative[*PSpecification],
  altStmt:sourcePluginParserAlternative[PStmt],
  altExp:sourcePluginParserAlternative[PExp],
  derivesFindFirst:regex,
 }
 x.self=x
 return x,true
}
func sourceDefaultPluginParserBindingsKnown(x *sourcePluginParserBindings)bool{
 return x!=nil&&x.self==x&&x.adtDecl!=nil&&x.decreases!=nil&&x.refute!=nil&&x.predicateInstance!=nil&&x.altDecl!=nil&&x.altSpec!=nil&&x.altStmt!=nil&&x.altExp!=nil&&x.derivesFindFirst!=nil
}
func sourcePluginManagerParserKnown(manager *SilverPluginManager,fp *FastParser)bool{
 if _,known:=sourceEmptyPluginManagerFields(manager);known{return true}
 o,known:=sourceArrayPluginManagerFields(manager);if !known||fp==nil||!sourceDefaultPluginParserBindingsKnown(o.parser)||o.plugins.Len()!=4{return false}
 // Selected actual original four default plugin instances in their
 // source ArraySeq order, each actual retained same FastParser.
 for i:=0;i<o.plugins.Len();i++{
  p,known:=o.plugins.At(i);if !known{return false}
  owner,known:=sourceDefaultPluginFields(p);if !known||owner.fp!=fp{return false}
  switch i{
  case 0:if _,ok:=p.(*AdtPlugin);!ok{return false}
  case 1:if _,ok:=p.(*TerminationPlugin);!ok{return false}
  case 2:if _,ok:=p.(*PredicateInstancePlugin);!ok{return false}
  case 3:if _,ok:=p.(*RefutePlugin);!ok{return false}
  }
 }
 return true
}
