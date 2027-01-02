// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// next consecutive logLevel and logger options. Only the qualified
// retained default Locale source route may supply the converter.
// Full Config owner, physical locale/CLI/effects remain unbound.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

type sourceDirectSiliconConfigLogPropsOptions struct {
    previous *sourceDirectSiliconConfigOptionPrefix
    localeOwner any
    logLevel *scallop.SourceScallopOption[string]
    logger *scallop.SourceSiliconStringPropertyLazyMap
}

func newSourceDirectSiliconConfigLogPropsOptions[L any](previous *sourceDirectSiliconConfigOptionPrefix,locale *sourceDirectDefaultLocaleOwner[L]) (*sourceDirectSiliconConfigLogPropsOptions,bool) {
    if previous==nil || previous.root==nil || !previous.root.Known() ||
        previous.enableSimplifiedUnfolds==nil || locale==nil || locale.self!=locale {
        return nil,false
    }
    root:=previous.root
    conv,known:=scallop.SourceScallopSingleConverter(locale.sourceLogLevelUppercase)
    if !known { return nil,false }
    v:=&sourceDirectSiliconConfigLogPropsOptions{previous:previous,localeOwner:locale}
    v.logLevel,known=scallop.SourceScallopExplicitOption(root,"logLevel",0,
        "One of the log levels ALL, TRACE, DEBUG, INFO, WARN, ERROR, OFF",
        func()(sourceoption.Option[string],bool){return sourceoption.None[string](),true},
        func(string)(bool,bool){return true,true},
        false,"arg",false,true,conv)
    if !known { return nil,false }
    // Original props[String]('L', descr, keyName, valueName) comes
    // strictly after the preceding logLevel opt definition.
    v.logger,known=root.SourceSiliconStringPropsL(
        "Set level of certain internal loggers","logger","level")
    if !known { return nil,false }
    return v,true
}
