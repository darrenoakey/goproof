// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FastParser.scala1061–1090/1138–1185 and
// ParserPluginTemplate.scala174–178 selected source storage.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption")
// A retained actual Extension closure; the physical P[_] context and
// original deferred parser callback (value, match, qualified) are supplied by the actual producer,
// not promoted from a native parser callback.
type sourceParserExtensionFn[A any] struct{
 self *sourceParserExtensionFn[A]
 run func(*fastparse.Ctx)(A,bool,bool)
}
func newSourceParserExtensionFn[A any](run func(*fastparse.Ctx)(A,bool,bool))(*sourceParserExtensionFn[A],bool){
 if run==nil{return nil,false};x:=&sourceParserExtensionFn[A]{run:run};x.self=x;return x,true
}
func sourceParserExtensionFnKnown[A any](f *sourceParserExtensionFn[A])bool{return f!=nil&&f.self==f&&f.run!=nil}
// Original Some(t) or Some(combine(s,t)); combine merely constructs a
// fresh closure. Its actual original P(left(ctx)|right(ctx)) stays
// deferred to the qualified parser alternative callback.
func sourceParserExtensionAdd[A any](old sourceoption.Option[*sourceParserExtensionFn[A]],t *sourceParserExtensionFn[A],alt func(*fastparse.Ctx,*sourceParserExtensionFn[A],*sourceParserExtensionFn[A])(A,bool,bool))(sourceoption.Option[*sourceParserExtensionFn[A]],bool){
 var no sourceoption.Option[*sourceParserExtensionFn[A]]
 if !old.Known()||!sourceParserExtensionFnKnown(t){return no,false}
 if old.IsEmpty(){return sourceoption.Some(t),true}
 s:=old.Get();if !sourceParserExtensionFnKnown(s)||alt==nil{return no,false}
 combined,known:=newSourceParserExtensionFn(func(ctx *fastparse.Ctx)(A,bool,bool){return alt(ctx,s,t)});if !known{return no,false}
 return sourceoption.Some(combined),true
}
type sourceMemberExtension=sourceParserExtensionFn[func(*PAnnotationsPosition)PMember]
type sourceExpExtension=sourceParserExtensionFn[PExp]
type sourceStmtExtension=sourceParserExtensionFn[PStmt]
type sourceSpecExtension=sourceParserExtensionFn[*PSpecification]
type sourceParserExtensionOwner struct{
 fp *FastParser
 self *sourceParserExtensionOwner
 newDeclAtEnd,newDeclAtStart sourceoption.Option[*sourceMemberExtension]
 newExpAtEnd,newExpAtStart sourceoption.Option[*sourceExpExtension]
 newStmtAtEnd,newStmtAtStart sourceoption.Option[*sourceStmtExtension]
 preSpecification,postSpecification,invSpecification sourceoption.Option[*sourceSpecExtension]
 keywords scalachamp.Set[PKeyword]
 keywordOps *scalachamp.Ops[PKeyword]
}
func sourcePluginKeywordTag(k PKeyword)(string,bool){
 switch k{case PAdtKeyword:return "PAdtKeyword",true;case PDerivesKeyword:return "PDerivesKeyword",true;case PWithoutKeyword:return "PWithoutKeyword",true;case PDecreasesKeyword:return "PDecreasesKeyword",true;case PRefuteKeyword:return "PRefuteKeyword",true};return "",false
}
func sourceParserExtensionOwnerKnown(o *sourceParserExtensionOwner,fp *FastParser)bool{
 return o!=nil&&o.self==o&&o.fp==fp&&o.keywordOps!=nil&&o.keywords.Valid()&&o.newDeclAtEnd.Known()&&o.newDeclAtStart.Known()&&o.newExpAtEnd.Known()&&o.newExpAtStart.Known()&&o.newStmtAtEnd.Known()&&o.newStmtAtStart.Known()&&o.preSpecification.Known()&&o.postSpecification.Known()&&o.invSpecification.Known()
}
func sourceParserExtensionOf(fp *FastParser)(*sourceParserExtensionOwner,bool){
 if fp==nil||!fp.sourceParserMode||fp.Self()!=fp{return nil,false}
 return fp.sourceParserExtension.GetQualified(func()(*sourceParserExtensionOwner,bool){
  o:=&sourceParserExtensionOwner{fp:fp};o.self=o
  o.newDeclAtEnd=sourceoption.None[*sourceMemberExtension]();o.newDeclAtStart=sourceoption.None[*sourceMemberExtension]()
  o.newExpAtEnd=sourceoption.None[*sourceExpExtension]();o.newExpAtStart=sourceoption.None[*sourceExpExtension]()
  o.newStmtAtEnd=sourceoption.None[*sourceStmtExtension]();o.newStmtAtStart=sourceoption.None[*sourceStmtExtension]()
  o.preSpecification=sourceoption.None[*sourceSpecExtension]();o.postSpecification=sourceoption.None[*sourceSpecExtension]();o.invSpecification=sourceoption.None[*sourceSpecExtension]()
  ops,known:=sourceParserAllKeywordOps();if !known{return nil,false}
  o.keywordOps=ops
  o.keywords,known=scalachamp.Empty(ops,scalachamp.SetFactory);if !known{return nil,false}
  return o,true
 },func(o *sourceParserExtensionOwner)bool{return sourceParserExtensionOwnerKnown(o,fp)})
}
