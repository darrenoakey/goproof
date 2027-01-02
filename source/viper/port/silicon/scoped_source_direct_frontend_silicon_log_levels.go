// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silicon.scala f6a8ac73 54203049
// setLogLevelsFromConfig source body. Actual retained Config and
// Scallop map/foreach/property owners; physical Logback/LoggerFactory,
// reflective class/package and logger mutations remain explicit effects.
package silicon

import "gobra-direct/viper/deps/scallop"

type sourceDirectSiliconLogLevelEffects[L,G any] struct {
    toLevel func(string)(L,bool)
    runnerLogger func()(G,bool)
    packageName func(*Silicon)(string,bool)
    loggerFactoryClassic func(string)(G,bool)
    setLevel func(G,L)bool
}

func sourceDirectSiliconSetLogLevelsFromConfig[L,G any](x *Silicon,w sourceDirectSiliconLogLevelEffects[L,G]) bool {
    if _,known:=sourceDirectSiliconOwner(x); !known { return false }
    owner,known:=sourceDirectNativeConfigOwner(x.Config())
    if !known || owner.validations.timeout.previous==nil { return false }
    // Original config.logLevel.map(Level.toLevel) is a transformed
    // ScallopOption, not reuse of its private cached value.
    option:=owner.validations.timeout.previous.logLevel
    transformed,known:=scallop.SourceScallopMap(option,func(s string)(L,bool){
        var unknown L
        if w.toLevel==nil { return unknown,false }
        return w.toLevel(s)
    })
    if !known { return false }
    if !transformed.Foreach(func(level L)bool{
        // Original SiliconRunner.logger.setLevel first.
        if w.runnerLogger==nil { return false }
        runner,known:=w.runnerLogger()
        if !known || w.setLevel==nil || !w.setLevel(runner,level) { return false }
        // Original LoggerFactory.getLogger(this.getClass.getPackage
        // .getName).asInstanceOf[Logger], then packageLogger.setLevel.
        if w.packageName==nil { return false }
        name,known:=w.packageName(x)
        if !known || w.loggerFactoryClassic==nil { return false }
        logger,known:=w.loggerFactoryClassic(name)
        if !known { return false }
        return w.setLevel(logger,level)
    }) { return false }

    // Original independent config.logger getter then LazyMap.foreach
    // in actual immutable Map iterator order.
    owner,known=sourceDirectNativeConfigOwner(x.Config())
    if !known || owner.validations.timeout.previous==nil { return false }
    loggers:=owner.validations.timeout.previous.logger
    return loggers.SourceForeach(func(loggerName,loggerLevelString string)bool{
        // Original logger retrieval/cast before Level.toLevel argument.
        if w.loggerFactoryClassic==nil { return false }
        logger,known:=w.loggerFactoryClassic(loggerName)
        if !known || w.toLevel==nil { return false }
        level,known:=w.toLevel(loggerLevelString)
        if !known || w.setLevel==nil { return false }
        return w.setLevel(logger,level)
    })
}
