// Selected SilverPluginManager original Class.forName/getConstructor
// source callback now routes to exact selected JDK21 lookup/copy and
// original default parser callbacks with actual fixed ADT regex.
// Class loading/metadata/access/invocation provider remains unbound.
package silver
func sourcePluginReflectionFromClasses(forName func(string)(*sourcePluginReflectClass,sourcePluginLookupKind),lookupData func(*sourcePluginReflectClass)(*sourceJavaConstructorLookup,bool),reporterClass,loggerClass,configClass,parserClass *sourcePluginReflectClass,ownedPlugin func(SilverPlugin)bool,past ...func(*sourcePluginReflection)(*sourceTerminationPAstBinding,bool))(*sourcePluginReflection,bool){
 if forName==nil||lookupData==nil||ownedPlugin==nil{return nil,false}
 // Actual fixed ADT regex provider, no native regexp substitution.
 parser,known:=sourceNewDefaultPluginParserBindings(sourceAdtRegexFindFirst);if !known{return nil,false}
 r:=&sourcePluginReflection{forName:forName,reporterClass:reporterClass,loggerClass:loggerClass,configClass:configClass,parserClass:parserClass,ownedPlugin:ownedPlugin,parser:parser}
 // Original getConstructor call site retains same exact Class and
 // original fresh varargs array. Actual lookup owner must match.
 r.lookup=func(clazz *sourcePluginReflectClass,params []*sourcePluginReflectClass)(*sourcePluginReflectConstructor,sourcePluginLookupKind){
  o,known:=lookupData(clazz)
  if !known||o==nil||o.clazz!=clazz{return nil,sourcePluginLookupTechnical}
  return sourceJavaLookupPublicConstructor(o,params)
 }
 if len(past)>1{return nil,false};if len(past)==1{r.pastProvider=past[0]}
 return r,sourcePluginReflectionKnown(r)
}
