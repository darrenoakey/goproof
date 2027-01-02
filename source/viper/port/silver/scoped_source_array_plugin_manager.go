// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilverPluginManager.scala22–40,82–94 source ArraySeq
// resolveAll and actual retained plugins/independent errors List.
package silver
import("strings";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourcearrayseq";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceArrayPluginManagerOwner struct{
 self *SilverPluginManager
 plugins sourcearrayseq.ArraySeq[SilverPlugin]
 errors sourcewriterlist.List[AbstractError]
 ownedPlugin func(SilverPlugin)bool
 parser *sourcePluginParserBindings
}
func sourceArrayPluginManagerFields(x *SilverPluginManager)(*sourceArrayPluginManagerOwner,bool){
 if x==nil||x.sourceArray==nil||x.sourceEmpty!=nil{return nil,false}
 owner:=x.sourceArray
 if owner.self!=x||owner.ownedPlugin==nil||!owner.plugins.Known()||!sourceProgramListMatches(owner.errors,x._errors)||owner.plugins.Len()!=len(x.plugins){return nil,false}
 for i:=0;i<owner.plugins.Len();i++{p,known:=owner.plugins.At(i);if !known||p!=x.plugins[i]||!owner.ownedPlugin(p){return nil,false}}
 return owner,true
}
func newSourceArrayPluginManager(plugins sourcearrayseq.ArraySeq[SilverPlugin],r *sourcePluginReflection)(*SilverPluginManager,bool){
 if !plugins.Known()||!sourcePluginReflectionKnown(r){return nil,false}
 errors:=sourcewriterlist.Nil[AbstractError]()
 x:=NewSilverPluginManager(plugins.Values());x._errors=errors.Values()
 x.sourceArray=&sourceArrayPluginManagerOwner{x,plugins,errors,r.ownedPlugin,r.parser}
 _,known:=sourceArrayPluginManagerFields(x);return x,known
}
func sourcePluginSplit(plugins string)(sourcearrayseq.ArraySeq[string],bool){
 // Original Java String.split(":") positive-width ASCII delimiter,
 // limit0 trims trailing empties but retains no-match String.
 for i:=0;i<len(plugins);i++{if plugins[i]>127{return sourcearrayseq.ArraySeq[string]{},false}}
 split:=strings.Split(plugins,":")
 if strings.Contains(plugins,":"){
  n:=len(split);for n>0&&split[n-1]==""{n--};split=split[:n]
 }
 return sourcearrayseq.FromSourceArray(len(split),func(i int)(string,bool){return split[i],true})
}
func sourceResolveAllPlugins(plugins string,reporter Reporter,logger *logging.Logger,config *sourceSilFrontendConfig,fp *FastParser,r *sourcePluginReflection)(sourcearrayseq.ArraySeq[SilverPlugin],bool){
 no:=sourcearrayseq.ArraySeq[SilverPlugin]{}
 names,known:=sourcePluginSplit(plugins);if !known{return no,false}
 resolved,known:=sourcearrayseq.Map(names,func(name string)(sourceoption.Option[SilverPlugin],bool){return sourceResolvePlugin(name,reporter,logger,config,fp,r)});if !known{return no,false}
 defined,known:=sourcearrayseq.Filter(resolved,func(o sourceoption.Option[SilverPlugin])(bool,bool){if !o.Known(){return false,false};return o.IsDefined(),true});if !known{return no,false}
 return sourcearrayseq.Map(defined,func(o sourceoption.Option[SilverPlugin])(SilverPlugin,bool){if !o.IsDefined(){return nil,false};return o.Get(),true})
}
func sourceNewPluginManagerSome(arg sourceoption.Option[string],reporter Reporter,logger *logging.Logger,config *sourceSilFrontendConfig,fp *FastParser,r *sourcePluginReflection)(*SilverPluginManager,bool){
 if !arg.Known()||!arg.IsDefined(){return nil,false}
 plugins,known:=sourceResolveAllPlugins(arg.Get(),reporter,logger,config,fp,r);if !known{return nil,false}
 return newSourceArrayPluginManager(plugins,r)
}
func sourceArrayPluginFold[T any](manager *SilverPluginManager,start T,callback func(T,SilverPlugin)(T,bool),pluginErrors func(SilverPlugin)(sourcewriterlist.List[AbstractError],bool))(sourceoption.Option[T],bool){
 var no sourceoption.Option[T]
 owner,known:=sourceArrayPluginManagerFields(manager);if !known||callback==nil||pluginErrors==nil{return no,false}
 acc:=sourceoption.Some(start)
 if !owner.plugins.Each(func(plugin SilverPlugin)bool{
  // Original foldLeft Some(nv),plugin; even after None
  // remaining elements are visited without plugin callbacks.
  pair:=&struct{acc sourceoption.Option[T];plugin SilverPlugin}{acc,plugin}
  if pair.acc.IsEmpty(){acc=sourceoption.None[T]();return true}
  next,known:=callback(pair.acc.Get(),pair.plugin);if !known{return false}
  errors,known:=pluginErrors(pair.plugin);if !known||!errors.Known(){return false}
  if errors.IsEmpty(){acc=sourceoption.Some(next);return true}
  left:=owner.errors
  // Original _errors ++= plugin.errors independently re-demands errors.
  errors,known=pluginErrors(pair.plugin);if !known||!errors.Known(){return false}
  owner.errors=sourcewriterlist.Concat(left,errors)
  manager._errors=owner.errors.Values()
  acc=sourceoption.None[T]()
  return true
 }){return no,false}
 return acc,true
}
