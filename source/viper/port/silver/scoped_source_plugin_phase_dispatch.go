// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilverPluginManager.scala45–49 beforeResolve/beforeTranslate
// actual selected default plugin callback folds.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourcePluginManagerBeforeResolve(manager *SilverPluginManager,input *PProgram)(sourceoption.Option[*PProgram],bool){
 if manager==nil{return sourceoption.Option[*PProgram]{},false}
 if manager.sourceEmpty!=nil{return sourceEmptyPluginFold(manager,input)}
 return sourceArrayPluginFold(manager,input,func(input *PProgram,p SilverPlugin)(*PProgram,bool){
  switch x:=p.(type){
  case *AdtPlugin:return sourceAdtBeforeResolve(x,input)
  case *TerminationPlugin:return sourceTerminationBeforeResolve(x,input)
  case *PredicateInstancePlugin,*RefutePlugin:
   // Actual inherited SilverPlugin.beforeResolve = input.
   if _,known:=sourceDefaultPluginFields(p);!known{return nil,false}
   if _,known:=sourcePProgramFields(input);!known{return nil,false};return input,true
  }
  return nil,false
 },sourcePluginErrors)
}
func sourcePluginManagerBeforeTranslate(manager *SilverPluginManager,input *PProgram)(sourceoption.Option[*PProgram],bool){
 if manager==nil{return sourceoption.Option[*PProgram]{},false}
 if manager.sourceEmpty!=nil{return sourceEmptyPluginFold(manager,input)}
 return sourceArrayPluginFold(manager,input,func(input *PProgram,p SilverPlugin)(*PProgram,bool){
  switch x:=p.(type){
  case *TerminationPlugin:return sourceTerminationBeforeTranslate(x,input)
  case *AdtPlugin,*PredicateInstancePlugin,*RefutePlugin:
   // Actual inherited SilverPlugin.beforeTranslate = input.
   if _,known:=sourceDefaultPluginFields(p);!known{return nil,false}
   if _,known:=sourcePProgramFields(input);!known{return nil,false};return input,true
  }
  return nil,false
 },sourcePluginErrors)
}
