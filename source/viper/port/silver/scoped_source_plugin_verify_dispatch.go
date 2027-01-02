// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilverPluginManager.scala51–55 actual selected plugin folds.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourcePluginManagerBeforeMethodFilter(manager *SilverPluginManager,input *Program)(sourceoption.Option[*Program],bool){
 if manager==nil{return sourceoption.Option[*Program]{},false}
 if manager.sourceEmpty!=nil{return sourceEmptyPluginFold(manager,input)}
 return sourceArrayPluginFold(manager,input,func(input *Program,p SilverPlugin)(*Program,bool){
   switch p.(type){
   case *AdtPlugin,*TerminationPlugin,*PredicateInstancePlugin,*RefutePlugin:
      // Actual inherited SilverPlugin.beforeMethodFilter identity.
      if _,k:=sourceDefaultPluginFields(p);!k{return nil,false}
      if _,k:=ScopedSourceProgramFieldsOf(input);!k{return nil,false};return input,true
   }
   return nil,false
 },sourcePluginErrors)
}
func sourcePluginManagerBeforeVerify(manager *SilverPluginManager,input *Program,format sourceDecreasesCommentString)(sourceoption.Option[*Program],bool){
 if manager==nil{return sourceoption.Option[*Program]{},false}
 if manager.sourceEmpty!=nil{return sourceEmptyPluginFold(manager,input)}
 return sourceArrayPluginFold(manager,input,func(input *Program,p SilverPlugin)(*Program,bool){
   // The actual formatter witness is demanded only by the
   // Termination callback; None accumulator never calls later hooks.
   switch x:=p.(type){
   case *AdtPlugin:return sourceAdtBeforeVerify(x,input)
   case *TerminationPlugin:return sourceTerminationBeforeVerify(x,input,format)
   case *PredicateInstancePlugin:return sourcePIBeforeVerify(x,input)
   case *RefutePlugin:return sourceRefuteBeforeVerify(x,input)
   }
   return nil,false
 },sourcePluginErrors)
}
