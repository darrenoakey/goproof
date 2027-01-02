// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FastParser.scala1091–1135 actual per-slot Option match;
// default extension closure or original retained selected Some.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/deps/sourceoption")
func sourceParserExtensionProjection[A any](o sourceoption.Option[*sourceParserExtensionFn[A]],defaultExtension func()Extension[A])Extension[A]{
 if !o.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser extension option"})}
 if o.IsEmpty(){
  // Original super default returns fresh context closure. The
  // physical native parser projection is deferred to that context,
  // including the default specification map of a failing parser.
  return func(ctx *fastparse.Ctx)(A,bool){return defaultExtension()(ctx)}
 }
 ext:=o.Get();if !sourceParserExtensionFnKnown(ext){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser extension closure"})}
 return func(ctx *fastparse.Ctx)(A,bool){
  v,matched,known:=ext.run(ctx);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser extension callback"})}
  return v,matched
 }
}
func sourceParserExtensionForBase(b *FastParserBase)*sourceParserExtensionOwner{
 fp,ok:=b.Self().(*FastParser);if !ok||fp==nil||fp.Base()!=b{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser extension receiver"})}
 o,known:=sourceParserExtensionOf(fp);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser extension owner"})}
 return o
}
func(b *FastParserBase)sourceOrNativeNewDeclAtStart()Extension[func(*PAnnotationsPosition)PMember]{
 if !b.sourceParserMode{return b.parserExtension_.NewDeclAtStart()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.newDeclAtStart,b.parserExtension_.ParserPluginTemplateBase.NewDeclAtStart)
}
func(b *FastParserBase)sourceOrNativeNewDeclAtEnd()Extension[func(*PAnnotationsPosition)PMember]{
 if !b.sourceParserMode{return b.parserExtension_.NewDeclAtEnd()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.newDeclAtEnd,b.parserExtension_.ParserPluginTemplateBase.NewDeclAtEnd)
}
func(b *FastParserBase)sourceOrNativeNewExpAtStart()Extension[PExp]{
 if !b.sourceParserMode{return b.parserExtension_.NewExpAtStart()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.newExpAtStart,b.parserExtension_.ParserPluginTemplateBase.NewExpAtStart)
}
func(b *FastParserBase)sourceOrNativeNewExpAtEnd()Extension[PExp]{
 if !b.sourceParserMode{return b.parserExtension_.NewExpAtEnd()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.newExpAtEnd,b.parserExtension_.ParserPluginTemplateBase.NewExpAtEnd)
}
func(b *FastParserBase)sourceOrNativeNewStmtAtStart()Extension[PStmt]{
 if !b.sourceParserMode{return b.parserExtension_.NewStmtAtStart()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.newStmtAtStart,b.parserExtension_.ParserPluginTemplateBase.NewStmtAtStart)
}
func(b *FastParserBase)sourceOrNativeNewStmtAtEnd()Extension[PStmt]{
 if !b.sourceParserMode{return b.parserExtension_.NewStmtAtEnd()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.newStmtAtEnd,b.parserExtension_.ParserPluginTemplateBase.NewStmtAtEnd)
}
func(b *FastParserBase)sourceOrNativePreSpecification()Extension[*PSpecification]{
 if !b.sourceParserMode{return b.parserExtension_.PreSpecification()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.preSpecification,b.parserExtension_.ParserPluginTemplateBase.PreSpecification)
}
func(b *FastParserBase)sourceOrNativePostSpecification()Extension[*PSpecification]{
 if !b.sourceParserMode{return b.parserExtension_.PostSpecification()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.postSpecification,b.parserExtension_.ParserPluginTemplateBase.PostSpecification)
}
func(b *FastParserBase)sourceOrNativeInvSpecification()Extension[*PSpecification]{
 if !b.sourceParserMode{return b.parserExtension_.InvSpecification()}
 o:=sourceParserExtensionForBase(b)
 return sourceParserExtensionProjection(o.invSpecification,b.parserExtension_.ParserPluginTemplateBase.InvSpecification)
}
