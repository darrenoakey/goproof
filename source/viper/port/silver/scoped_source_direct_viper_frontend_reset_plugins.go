// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silver SilFrontend.scala b292849a resetPlugins.
// Actual source Config, List.groupBy and Map tuple iteration, existing
// plugin split and ArraySeq owners. No native plugin/map/default or
// reporter delivery/physical reflection invocation here.
package silver

import (
    "strings"
    "unicode/utf8"

    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcearrayseq"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Existing selected JVM String value operations; physical String
// identity is outside this logical valid UTF-8 value scope.
func sourceDirectPluginStringEqual(a,b string)(bool,bool) {
    if !utf8.ValidString(a) || !utf8.ValidString(b) { return false,false }
    return a==b,true
}

// Original List ++ original split(":").toSeq actual ArraySeq.
// ArraySeq.scala55cfa4ba and ArrayOps.scala08758e2a ArrayIterator
// pos/len/independent next bounds; immutable source array retained.
func sourceDirectPluginAppendArraySeq(left sourcewriterlist.List[string],right sourcearrayseq.ArraySeq[string])(sourcewriterlist.List[string],bool) {
    if !right.Known() { return sourcewriterlist.List[string]{},false }
    return sourcewriterlist.AppendIterableQualified(left,func()(func()(bool,bool),func()(string,bool),bool){
        pos:=0
        length:=right.Len()
        return func()(bool,bool){return pos<length,true},
            func()(string,bool){
                if pos>=right.Len() { return "",false }
                value,known:=right.At(pos)
                if !known { return "",false }
                pos++
                return value,true
            },true
    })
}

// Original groupBy(identity).collect { case (x,instances) if
// instances.length > 1 => x }. Actual mutable HashMap + List builders,
// immutable HashMap emission and concrete pair iterator; no Go map
// grouping or sorted duplicate order. Collision tuple identity held
// by the existing selected iterator contract.
func sourceDirectPluginDuplicateNames(names sourcewriterlist.List[string])(sourcewriterlist.List[string],bool) {
    unknown:=sourcewriterlist.List[string]{}
    keys,known:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,sourceDirectPluginStringEqual,sourceDirectPluginStringEqual)
    if !known { return unknown,false }
    grouped,known:=sourcewriterlist.GroupBy(names,keys,func(name string)(string,bool){return name,utf8.ValidString(name)})
    if !known { return unknown,false }
    var iterator *scalachamp.SourceMapPairIterator[string,sourcewriterlist.List[string]]
    opened:=false
    return sourcewriterlist.FromIteratorQualified(func()(string,bool,bool){
        if !opened {
            var known bool
            iterator,known=scalachamp.NewSourceMapPairIterator(grouped)
            if !known { return "",false,false }
            opened=true
        }
        for {
            more,known:=iterator.HasNext()
            if !known { return "",false,false }
            if !more { return "",false,true }
            pair,known:=iterator.Next()
            if !known || pair==nil || !pair.Value.Known() { return "",false,false }
            if pair.Value.Len()>1 { return pair.Key,true,true }
        }
    })
}

// Actual original plugin manager companion, reflection and reporter
// owners. SetPluginManager retains the source Some cell, not rt.Option.
type ScopedSourceAPIResetPluginEffects struct {
    ManagerModule func()bool
    Reflection *ScopedSourcePluginReflection
    Report func(Reporter,Message)bool
    SetPluginManager func(PluginAwareReporter,sourceoption.Option[*SilverPluginManager])bool
}

func(b *SilFrontendBase) ScopedSourceAPIResetPlugins(self ViperFrontendAPI,w ScopedSourceAPIResetPluginEffects) bool {
    if b==nil || self==nil || b.Self()!=self || b.sourceAPIPhaseSelf!=self ||
        b.fp_==nil || !b.fp_.sourceParserMode || !sourceFrontendPluginNamesKnown(b) { return false }
    config,known:=sourceFrontendConfigValue(b)
    if !known { return false }
    pluginsArg:=sourceoption.None[string]()
    if config!=nil {
        // Original independent _config.enableSmokeDetection() and
        // source Seq(smokeDetectionPlugin,refutePlugin) or Seq.empty.
        config,known=sourceFrontendConfigValue(b)
        if !known || config==nil { return false }
        smokeEnabled,known:=config.enableSmokeDetection.Apply()
        if !known { return false }
        smoke:=sourcewriterlist.Nil[string]()
        if smokeEnabled { smoke=sourcewriterlist.Literal(b.smokeDetectionPlugin,b.refutePlugin) }

        config,known=sourceFrontendConfigValue(b)
        if !known || config==nil { return false }
        disableDefault,known:=config.disableDefaultPlugins.Apply()
        if !known { return false }
        defaults:=sourcewriterlist.Nil[string]()
        if !disableDefault {
            defaults,known=sourcewriterlist.FilterQualified(b.sourceDefaultPlugins,func(name string)(bool,bool){
                found,known:=sourcewriterlist.FindQualified(smoke,func(candidate string)(bool,bool){
                    return sourceDirectPluginStringEqual(candidate,name)
                })
                return known && found.IsEmpty(),known
            })
            if !known { return false }
        }
        names:=sourcewriterlist.Concat(smoke,defaults)

        // Original independent _config.plugin.toOption, map split.toSeq
        // then getOrElse(Seq.empty), then append; actual source strings.
        config,known=sourceFrontendConfigValue(b)
        if !known || config==nil { return false }
        configured,known:=config.plugin.ToOption()
        if !known { return false }
        if configured.IsDefined() {
            additional,known:=sourcePluginSplit(configured.Get())
            if !known { return false }
            names,known=sourceDirectPluginAppendArraySeq(names,additional)
            if !known { return false }
        } else {
            names=sourcewriterlist.Concat(names,sourcewriterlist.Nil[string]())
        }

        duplicates,known:=sourceDirectPluginDuplicateNames(names)
        if !known { return false }
        if !duplicates.IsEmpty() {
            reporter:=self.Reporter()
            var text strings.Builder
            first:=true
            duplicates.Each(func(name string){
                if !first { text.WriteString(", ") }
                first=false
                text.WriteString(name)
            })
            warning:=NewConfigurationWarning("The following plugins will be executed multiple times, which is most likely a configuration mistake: "+text.String()+".")
            if w.Report==nil || !w.Report(reporter,warning) { return false }
        }
        if !names.IsEmpty() { pluginsArg=sourceoption.Some(sourceSilFrontendPluginNameJoin(names)) }
    }

    // Original SilverPluginManager companion receiver before curried
    // reporter, logger, _config, fp argument demands.
    if w.ManagerModule==nil || !w.ManagerModule() { return false }
    reporter:=self.Reporter()
    logger:=self.Logger()
    config,known=sourceFrontendConfigValue(b)
    if !known { return false }
    fp:=b.fp_
    var manager *SilverPluginManager
    if pluginsArg.IsDefined() {
        manager,known=sourceNewPluginManagerSome(pluginsArg,reporter,logger,config,fp,w.Reflection)
        if !known { return false }
    } else {
        manager=sourceNewEmptyPluginManagerForConfig(pluginsArg,reporter,logger,config,fp)
    }
    if manager==nil { return false }
    b.plugins_=manager
    // Original independent reporter getter/type match after assignment.
    if aware,ok:=self.Reporter().(PluginAwareReporter); ok {
        if w.SetPluginManager==nil || !w.SetPluginManager(aware,sourceoption.Some(manager)) { return false }
    }
    return true
}
