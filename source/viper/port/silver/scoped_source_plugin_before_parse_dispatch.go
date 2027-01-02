// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilverPluginManager.scala42–43 actual beforeParse fold.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourcePluginManagerErrors(manager *SilverPluginManager)(sourcewriterlist.List[AbstractError],bool){
 if o,known:=sourceEmptyPluginManagerFields(manager);known{return o.errors,true}
 if o,known:=sourceArrayPluginManagerFields(manager);known{return o.errors,true}
 return sourcewriterlist.List[AbstractError]{},false
}
func sourcePluginManagerBeforeParse(manager *SilverPluginManager,input string,isImported bool)(sourceoption.Option[string],bool){
 if manager==nil{return sourceoption.Option[string]{},false}
 if manager.sourceEmpty!=nil{return sourceEmptyPluginFold(manager,input)}
 o,known:=sourceArrayPluginManagerFields(manager);if !known{return sourceoption.Option[string]{},false}
 // Actual callback is not demanded by the fold on None, and the
 // selected plugin's actual source errors getter remains independent.
 return sourceArrayPluginFold(manager,input,func(input string,p SilverPlugin)(string,bool){
  switch x:=p.(type){
  case *AdtPlugin:return sourceAdtBeforeParse(x,input,isImported,o.parser)
  case *TerminationPlugin:return sourceTerminationBeforeParse(x,input,isImported,o.parser)
  case *PredicateInstancePlugin:return sourcePredicateInstanceBeforeParse(x,input,isImported,o.parser)
  case *RefutePlugin:return sourceRefuteBeforeParse(x,input,isImported,o.parser)
  };return "",false
 },sourcePluginErrors)
}
