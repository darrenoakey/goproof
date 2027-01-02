// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Adt/Termination/Refute beforeParse, retained parser extension
// slots and actual keyword Set. Parser/regex producers held at callbacks.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption")
func sourceParserExtensionAddKeywords(o *sourceParserExtensionOwner,args ...PKeyword)bool{
 if o==nil||!sourceParserExtensionOwnerKnown(o,o.fp){return false}
 // Original Set.apply complete builder before _extendedKeywords ++=.
 builder,known:=scalachamp.NewBuilder(o.keywordOps,scalachamp.SetFactory);if !known{return false}
 for _,k:=range args{if !builder.Add(k){return false}}
 incoming:=builder.Result()
 next,_,known:=scalachamp.Concat(o.keywords,incoming);if !known{return false};o.keywords=next;return true
}
type sourcePluginParserBindings struct{
 self *sourcePluginParserBindings
 adtDecl func(*AdtPlugin,*fastparse.Ctx)(func(*PAnnotationsPosition)PMember,bool,bool)
 decreases func(*TerminationPlugin,*fastparse.Ctx)(*PSpecification,bool,bool)
 refute func(*RefutePlugin,*fastparse.Ctx)(PStmt,bool,bool)
 predicateInstance func(*PredicateInstancePlugin,*fastparse.Ctx)(PExp,bool,bool)
 altDecl func(*fastparse.Ctx,*sourceMemberExtension,*sourceMemberExtension)(func(*PAnnotationsPosition)PMember,bool,bool)
 altSpec func(*fastparse.Ctx,*sourceSpecExtension,*sourceSpecExtension)(*PSpecification,bool,bool)
 altStmt func(*fastparse.Ctx,*sourceStmtExtension,*sourceStmtExtension)(PStmt,bool,bool)
 altExp func(*fastparse.Ctx,*sourceExpExtension,*sourceExpExtension)(PExp,bool,bool)
 // Actual fresh Regex then findFirstIn callback; the literal original
 // pattern is passed unmodified. Physical JVM regex backing held.
 derivesFindFirst func(string,string)(sourceoption.Option[string],bool)
}
func sourceAdtBeforeParse(x *AdtPlugin,input string,isImported bool,b *sourcePluginParserBindings)(string,bool){
 owner,known:=sourceDefaultPluginFields(x);if !known||b==nil{return "",false}
 // Initial config is actual null, so original deactivated is false.
 if !isImported{
  ext,known:=sourceParserExtensionOf(owner.fp);if !known{return "",false}
  if !sourceParserExtensionAddKeywords(ext,PAdtKeyword,PDerivesKeyword,PWithoutKeyword){return "",false}
  ext,known=sourceParserExtensionOf(owner.fp);if !known{return "",false}
  // Original adtDecl(_) new closure, parser body deferred.
  t,known:=newSourceParserExtensionFn(func(ctx *fastparse.Ctx)(func(*PAnnotationsPosition)PMember,bool,bool){if b.adtDecl==nil{return nil,false,false};return b.adtDecl(x,ctx)});if !known{return "",false}
  result,known:=sourceParserExtensionAdd(ext.newDeclAtEnd,t,b.altDecl);if !known{return "",false};ext.newDeclAtEnd=result
 }
 if b.derivesFindFirst==nil{return "",false}
 matched,known:=b.derivesFindFirst("import[\\s]+<adt\\/derives\\.vpr>",input);if !known||!matched.Known(){return "",false}
 if matched.IsDefined(){x.derivesImported=true}
 return input,true
}
func sourceTerminationBeforeParse(x *TerminationPlugin,input string,isImported bool,b *sourcePluginParserBindings)(string,bool){
 owner,known:=sourceDefaultPluginFields(x);if !known||b==nil{return "",false}
 ext,known:=sourceParserExtensionOf(owner.fp);if !known{return "",false}
 if !sourceParserExtensionAddKeywords(ext,PDecreasesKeyword){return "",false}
 // Independent original member getter and fresh decreases(_)
 // closure per pre/post/invariant registration.
 ext,known=sourceParserExtensionOf(owner.fp);if !known{return "",false}
 pre,known:=newSourceParserExtensionFn(func(ctx *fastparse.Ctx)(*PSpecification,bool,bool){if b.decreases==nil{return nil,false,false};return b.decreases(x,ctx)});if !known{return "",false}
 v,known:=sourceParserExtensionAdd(ext.preSpecification,pre,b.altSpec);if !known{return "",false};ext.preSpecification=v
 ext,known=sourceParserExtensionOf(owner.fp);if !known{return "",false}
 post,known:=newSourceParserExtensionFn(func(ctx *fastparse.Ctx)(*PSpecification,bool,bool){if b.decreases==nil{return nil,false,false};return b.decreases(x,ctx)});if !known{return "",false}
 v,known=sourceParserExtensionAdd(ext.postSpecification,post,b.altSpec);if !known{return "",false};ext.postSpecification=v
 ext,known=sourceParserExtensionOf(owner.fp);if !known{return "",false}
 inv,known:=newSourceParserExtensionFn(func(ctx *fastparse.Ctx)(*PSpecification,bool,bool){if b.decreases==nil{return nil,false,false};return b.decreases(x,ctx)});if !known{return "",false}
 v,known=sourceParserExtensionAdd(ext.invSpecification,inv,b.altSpec);if !known{return "",false};ext.invSpecification=v
 return input,true
}
func sourceRefuteBeforeParse(x *RefutePlugin,input string,isImported bool,b *sourcePluginParserBindings)(string,bool){
 owner,known:=sourceDefaultPluginFields(x);if !known||b==nil{return "",false}
 ext,known:=sourceParserExtensionOf(owner.fp);if !known{return "",false}
 if !sourceParserExtensionAddKeywords(ext,PRefuteKeyword){return "",false}
 ext,known=sourceParserExtensionOf(owner.fp);if !known{return "",false}
 t,known:=newSourceParserExtensionFn(func(ctx *fastparse.Ctx)(PStmt,bool,bool){if b.refute==nil{return nil,false,false};return b.refute(x,ctx)});if !known{return "",false}
 v,known:=sourceParserExtensionAdd(ext.newStmtAtEnd,t,b.altStmt);if !known{return "",false};ext.newStmtAtEnd=v
 return input,true
}

func sourcePredicateInstanceBeforeParse(x *PredicateInstancePlugin,input string,isImported bool,b *sourcePluginParserBindings)(string,bool){
 owner,known:=sourceDefaultPluginFields(x);if !known||b==nil{return "",false}
 ext,known:=sourceParserExtensionOf(owner.fp);if !known{return "",false}
 t,known:=newSourceParserExtensionFn(func(ctx *fastparse.Ctx)(PExp,bool,bool){if b.predicateInstance==nil{return nil,false,false};return b.predicateInstance(x,ctx)});if !known{return "",false}
 v,known:=sourceParserExtensionAdd(ext.newExpAtStart,t,b.altExp);if !known{return "",false};ext.newExpAtStart=v
 return input,true
}
