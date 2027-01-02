// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilFrontend.scala120–147 actual eager nonempty initial
// plugin manager, before subsequent derived class initialization.
package silver
// Opaque source witness only actual class metadata/constructor provider
// can qualify. No native plugin registry promotion.
type ScopedSourcePluginReflection=sourcePluginReflection
func sourceFrontendPluginNamesKnown(b *SilFrontendBase)bool{
 if b==nil||!b.sourceDefaultPlugins.Known()||b.sourceDefaultPlugins.Len()!=len(b.defaultPlugins){return false}
 i:=0;known:=true
 b.sourceDefaultPlugins.Each(func(n string){if n!=b.defaultPlugins[i]{known=false};i++})
 return known
}
func sourceInitSilFrontendPlugins(b *SilFrontendBase,self SilFrontend,w *sourcePluginReflection)bool{
 if !sourceFrontendPluginNamesKnown(b)||b.Self()!=self||b.fp_==nil||!b.fp_.sourceParserMode||b.plugins_!=nil||b.config_!=nil||b.sourceCLIConfig!=nil{return false}
 arg,known:=sourceSilFrontendInitialPluginArg(b.sourceDefaultPlugins);if !known{return false}
 // Original first-list match and independent second-list getters.
 reporter:=self.Reporter();logger:=self.Logger();config:=b.sourceCLIConfig;fp:=b.fp_
 if arg.IsEmpty(){return false} // selected actual initial four plugins only
 manager,known:=sourceNewPluginManagerSome(arg,reporter,logger,config,fp,w);if !known{return false}
 b.plugins_=manager
 return true
}
func sourceInitialFrontendPlugins(b *SilFrontendBase)(*SilverPluginManager,bool){
 if !sourceFrontendPluginNamesKnown(b)||b.fp_==nil||!b.fp_.sourceParserMode{return nil,false}
 _,known:=sourceArrayPluginManagerFields(b.plugins_);if !known{return nil,false}
 return b.plugins_,true
}
