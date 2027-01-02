// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilverPluginManager.scala117–146 selected source resolve
// constructor reflection sequence, actual source Class/constructor
// witness mandatory; native registry not promoted.
package silver
import("gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourceoption")
type sourcePluginLookupKind uint8
const(sourcePluginLookupTechnical sourcePluginLookupKind=iota;sourcePluginLookupSuccess;sourcePluginLookupNoSuchMethod;sourcePluginLookupClassNotFound)
type sourcePluginReflectClass struct{
 self *sourcePluginReflectClass
 // Actual Class instance witness; getConstructor input retains exact
 // original source class identities and selected order.
 getConstructor func([]*sourcePluginReflectClass)(*sourcePluginReflectConstructor,sourcePluginLookupKind)
}
type sourcePluginReflectConstructor struct{
 self *sourcePluginReflectConstructor
 newInstance func([]any)(any,sourcePluginLookupKind)
}
type sourcePluginReflection struct{
 forName func(string)(*sourcePluginReflectClass,sourcePluginLookupKind)
 lookup func(*sourcePluginReflectClass,[]*sourcePluginReflectClass)(*sourcePluginReflectConstructor,sourcePluginLookupKind)
 reporterClass,loggerClass,configClass,parserClass *sourcePluginReflectClass
 ownedPlugin func(SilverPlugin)bool
 parser *sourcePluginParserBindings
 pastProvider func(*sourcePluginReflection)(*sourceTerminationPAstBinding,bool)
}
func sourcePluginClassKnown(c *sourcePluginReflectClass)bool{return c!=nil&&c.self==c}
func sourcePluginReflectionKnown(r *sourcePluginReflection)bool{
 return r!=nil&&r.forName!=nil&&r.lookup!=nil&&r.ownedPlugin!=nil&&sourcePluginClassKnown(r.reporterClass)&&sourcePluginClassKnown(r.loggerClass)&&sourcePluginClassKnown(r.configClass)&&sourcePluginClassKnown(r.parserClass)
}
func sourcePluginConstructorKnown(c *sourcePluginReflectConstructor)bool{return c!=nil&&c.self==c&&c.newInstance!=nil}
func sourceResolvePlugin(clazzName string,reporter Reporter,logger *logging.Logger,cmdArgs *sourceSilFrontendConfig,fp *FastParser,r *sourcePluginReflection)(sourceoption.Option[SilverPlugin],bool){
 var no sourceoption.Option[SilverPlugin]
 if !sourcePluginReflectionKnown(r)||fp==nil||!fp.sourceParserMode{return no,false}
 if cmdArgs!=nil&&!cmdArgs.known(){return no,false}
 // Original Class.forName before actual four-Class constructor varargs.
 clazz,status:=r.forName(clazzName)
 var instance sourceoption.Option[any]
 if status==sourcePluginLookupClassNotFound{
  instance=sourceoption.None[any]()
 }else{
  if status!=sourcePluginLookupSuccess||!sourcePluginClassKnown(clazz){return no,false}
  constructor,status:=r.lookup(clazz,[]*sourcePluginReflectClass{r.reporterClass,r.loggerClass,r.configClass,r.parserClass})
  if status==sourcePluginLookupNoSuchMethod{
   // Original fallback repeats Class.forName, then zero-Class varargs.
   again,status:=r.forName(clazzName)
   if status!=sourcePluginLookupSuccess||!sourcePluginClassKnown(again){return no,false}
   zero,status:=r.lookup(again,make([]*sourcePluginReflectClass,0))
   if status!=sourcePluginLookupSuccess||!sourcePluginConstructorKnown(zero){return no,false}
   value,status:=zero.newInstance(make([]any,0));if status!=sourcePluginLookupSuccess||value==nil{return no,false}
   instance=sourceoption.Some(value)
  }else{
   if status!=sourcePluginLookupSuccess||!sourcePluginConstructorKnown(constructor){return no,false}
   var configArg any
   if cmdArgs!=nil{configArg=cmdArgs} // actual null or same source owner
   value,status:=constructor.newInstance([]any{reporter,logger,configArg,fp})
   if status!=sourcePluginLookupSuccess||value==nil{return no,false}
   instance=sourceoption.Some(value)
  }
 }
 // Original clazz match: Some instance then isInstanceOf and fresh Some.
 // PluginNotFound/WrongType/WrongArgs error formatting held.
 if instance.IsEmpty(){return no,false}
 plugin,ok:=instance.Get().(SilverPlugin)
 if !ok||plugin==nil||!r.ownedPlugin(plugin){return no,false}
 if termination,ok:=plugin.(*TerminationPlugin);ok{
  owner,known:=sourceDefaultPluginFields(termination);if !known||owner.pastReflection!=nil{return no,false}
  owner.pastReflection=r
 }
 return sourceoption.Some[SilverPlugin](plugin),true
}
