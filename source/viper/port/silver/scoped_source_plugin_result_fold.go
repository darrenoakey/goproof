// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SilverPluginManager.scala57–64, independent foldLefts.
package silver
func sourcePluginResultFold(manager *SilverPluginManager,input VerificationResult,callback func(VerificationResult,SilverPlugin)(VerificationResult,bool))(VerificationResult,bool){
 if callback==nil{return nil,false}
 if _,k:=sourceEmptyPluginManagerFields(manager);k{return input,true}
 owner,k:=sourceArrayPluginManagerFields(manager);if !k{return nil,false}
 acc:=input
 if !owner.plugins.Each(func(plugin SilverPlugin)bool{
    if _,k:=sourceDefaultPluginFields(plugin);!k{return false}
    next,k:=callback(acc,plugin);if !k{return false};acc=next;return true
 }){return nil,false}
 return acc,true
}
func sourcePluginMapEntity(manager *SilverPluginManager,entity Entity,input VerificationResult)(VerificationResult,bool){
 return sourcePluginResultFold(manager,input,func(acc VerificationResult,p SilverPlugin)(VerificationResult,bool){
   switch x:=p.(type){
   case *AdtPlugin:return x.MapEntityVerificationResult(entity,acc),true
   case *TerminationPlugin:return sourceTerminationMapVerificationResult(x,acc)
   case *PredicateInstancePlugin:return sourcePIMapVerificationResult(x,acc)
   case *RefutePlugin:
      n,k:=entity.(Node);if !k{return nil,false};return sourceRefuteMapVerificationResult(x,n,acc,sourcePrettyRenderRefutationNode)
   }
   return nil,false
 })
}
func sourcePluginMapProgram(manager *SilverPluginManager,program *Program,input VerificationResult)(VerificationResult,bool){
 return sourcePluginResultFold(manager,input,func(acc VerificationResult,p SilverPlugin)(VerificationResult,bool){
   switch x:=p.(type){
   case *AdtPlugin:return x.MapVerificationResult(program,acc),true
   case *TerminationPlugin:return sourceTerminationMapVerificationResult(x,acc)
   case *PredicateInstancePlugin:return sourcePIMapVerificationResult(x,acc)
   case *RefutePlugin:return sourceRefuteMapVerificationResult(x,program,acc,sourcePrettyRenderRefutationNode)
   }
   return nil,false
 })
}
func sourcePluginBeforeFinish(manager *SilverPluginManager,input VerificationResult)(VerificationResult,bool){
 return sourcePluginResultFold(manager,input,func(acc VerificationResult,p SilverPlugin)(VerificationResult,bool){
    return p.BeforeFinish(acc),true
 })
}
