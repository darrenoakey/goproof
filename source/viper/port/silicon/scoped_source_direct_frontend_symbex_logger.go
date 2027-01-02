// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 logger/SymbExLogger.scala
// 3d8622ac, ofConfig(config,reporter). Actual retained Config and
// source logger constructor/module providers. File reading, reporter
// delivery, logger effects and verification are not invoked here.
package silicon

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/silver"
)

type sourceDirectSymbExLoggerEffects struct {
    module func()bool
    newStateReporter func(silver.Reporter,int64)(*StateReporter,bool)
    symbExLogCompanion func()bool
    parseLogConfig func(*Config)(*LogConfig,bool)
    symbExLog func(*LogConfig,sourceoption.Option[*StateReporter])(SymbExLogger[MemberSymbExLogger],bool)
    newStateReportingLog func(*StateReporter)(SymbExLogger[MemberSymbExLogger],bool)
    noopLog func()(SymbExLogger[MemberSymbExLogger],bool)
}

// Original ofConfig body; caller accessed the actual SymbExLogger
// module before evaluating config and reporter arguments. A caller
// that cannot establish the source module owner cannot enter this body.
func sourceDirectSymbExLoggerOfConfig(config *Config,reporter silver.Reporter,w *sourceDirectSymbExLoggerEffects)(SymbExLogger[MemberSymbExLogger],bool) {
    owner,known:=sourceDirectNativeConfigOwner(config)
    if !known || w==nil || owner.validations.parallel==nil { return nil,false }

    // Actual reportStateAfter.toOption.filter(_ > 0).map(seconds =>
    // new StateReporter(reporter,seconds * 1000L)).
    value,known:=owner.validations.parallel.reportStateAfter.ToOption()
    if !known { return nil,false }
    stateReporter:=sourceoption.None[*StateReporter]()
    if value.IsDefined() && value.Get()>0 {
        if w.newStateReporter==nil { return nil,false }
        seconds:=value.Get()
        reporterValue,known:=w.newStateReporter(reporter,int64(seconds)*1000)
        if !known || reporterValue==nil { return nil,false }
        stateReporter=sourceoption.Some(reporterValue)
    }
    ide,known:=owner.base.ScopedSiliconSourceIdeModeAdvanced()
    if !known { return nil,false }
    enabled,known:=ide.Apply()
    if !known { return nil,false }
    if enabled {
        // Original SymbExLog companion receiver before parseLogConfig
        // argument, then the same retained stateReporter Option.
        if w.symbExLogCompanion==nil || !w.symbExLogCompanion() || w.parseLogConfig==nil { return nil,false }
        configValue,known:=w.parseLogConfig(config)
        if !known || w.symbExLog==nil { return nil,false }
        return w.symbExLog(configValue,stateReporter)
    }
    if stateReporter.IsDefined() {
        if w.newStateReportingLog==nil { return nil,false }
        return w.newStateReportingLog(stateReporter.Get())
    }
    // Original NoopSymbExLog singleton, not a fabricated nil/default log.
    if w.noopLog==nil { return nil,false }
    return w.noopLog()
}
