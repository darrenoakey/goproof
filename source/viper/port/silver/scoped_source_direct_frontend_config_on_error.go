// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silver 0fc31d20 SilFrontEndConfig.scala 8caa794d,
// override onError(e: Throwable). Actual nominal Scala matcher and
// source formatter/println authorities retained, no native dispatch.
package silver

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

// E is the actual source Throwable identity; the matcher callbacks are
// the concrete original type/module/extractor owners. No error string
// classification or fallback to an arbitrary error class.
type ScopedSourceSiliconConfigErrorEffects[E any] struct {
    MatchVersion func(E)(bool,bool)
    MatchHelp func(E)(bool,bool)
    MatchScallopException func(E)(sourceoption.Option[string],bool)
    FormatHelp func(*scallop.SourceScallopHelpFormatter,*scallop.SourceScallopHelpBuilder,string)(string,bool)
    Println func(string)bool
}

// A known None means onError returned normally; a known Some is the
// exact original unhandled throwable to propagate. Unknown physical or
// source effects remain unknown, not a replacement throwable.
func ScopedSourceSiliconConfigOnError[E any](c *ScopedSourceSiliconFrontendBaseConfig,e E,w ScopedSourceSiliconConfigErrorEffects[E]) (sourceoption.Option[E],bool) {
    unknown:=sourceoption.Option[E]{}
    if !c.known() || c.projectName!="Silicon" { return unknown,false }
    c.exit=true

    if w.MatchVersion==nil { return unknown,false }
    version,known:=w.MatchVersion(e)
    if !known { return unknown,false }
    if version {
        text,known:=c.root.SourceScallopRootVersion()
        if !known || w.Println==nil || !w.Println(text) { return unknown,false }
        return sourceoption.None[E](),true
    }

    if w.MatchHelp==nil { return unknown,false }
    help,known:=w.MatchHelp(e)
    if !known { return unknown,false }
    if help {
        c.printHelp=true
        if !c.root.SourceScallopRootHelpWidth(120) { return unknown,false }
        if !c.root.SourceScallopRootPrintHelp(w.FormatHelp,w.Println) { return unknown,false }
        return sourceoption.None[E](),true
    }

    if w.MatchScallopException==nil { return unknown,false }
    message,known:=w.MatchScallopException(e)
    if !known || !message.Known() { return unknown,false }
    if message.IsDefined() {
        c.error=sourceoption.Some(message.Get())
        return sourceoption.None[E](),true
    }
    return sourceoption.Some(e),true
}
