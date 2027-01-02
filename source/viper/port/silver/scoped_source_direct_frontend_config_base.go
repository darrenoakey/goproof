// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silver 0fc31d20 SilFrontEndConfig.scala
// 8caa794d31a028fee61c196581618fa6a9967103 and Silicon Config.scala
// f6a8ac73 7d9c58fb. Narrow actual superclass owner export and
// source File validation body; physical File operations unbound.
package silver

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Same selected actual source superclass object, not a native
// SilFrontendConfigBase projection or alternate root.
type ScopedSourceSiliconFrontendBaseConfig = sourceSilFrontendConfig

type ScopedSourceConfigFileEffects[F any] struct {
    NewFile func(string)(F,bool)
    IsFile func(F)(bool,bool)
    CanRead func(F)(bool,bool)
}

// Original protected validateFileOpt(optionName,filepath) source body.
// Actual Java File constructor and File.isFile/canRead providers are
// required, with the original short-circuit and exact diagnostic text.
// No direct filesystem calls or native path substitution.
func ScopedSourceConfigValidateFile[F any](effects ScopedSourceConfigFileEffects[F],optionName,filepath string) (*scallop.SourceScallopValidationResult,bool) {
    if effects.NewFile==nil || effects.IsFile==nil || effects.CanRead==nil {
        return nil,false
    }
    file,known:=effects.NewFile(filepath)
    if !known { return nil,false }
    isFile,known:=effects.IsFile(file)
    if !known { return nil,false }
    if !isFile {
        return scallop.SourceScallopValidationLeft("Cannot find file '"+filepath+"' from '"+optionName+"' argument"),true
    }
    canRead,known:=effects.CanRead(file)
    if !known { return nil,false }
    if !canRead {
        return scallop.SourceScallopValidationLeft("Cannot read from file '"+filepath+"' from '"+optionName+"' argument'"),true
    }
    return scallop.SourceScallopValidationRight(),true
}

// Original selected Silicon Config extends SilFrontendConfig(args,
// "Silicon"). Delegate to the existing exact source superclass
// constructor. Effects and converter/module providers remain explicit;
// no synthetic Config or source qualification through the native path.
func NewScopedSourceSiliconFrontendBaseConfig[F,P,U,R any](args sourcewriterlist.List[string],effects scallop.SourceScallopConcreteEffects,module func()(*scallop.SourceScallopPackageConverters[F,P,U,R],bool),convertCounterexample func(string)(CounterexampleModel,bool),fileEffects ScopedSourceConfigFileEffects[F]) (*ScopedSourceSiliconFrontendBaseConfig,bool) {
    if fileEffects.NewFile==nil || fileEffects.IsFile==nil || fileEffects.CanRead==nil {
        return nil,false
    }
    return newSourceSilFrontendConfig(args,"Silicon",effects,module,convertCounterexample,
        func(optionName,filepath string)(*scallop.SourceScallopValidationResult,bool){
            return ScopedSourceConfigValidateFile(fileEffects,optionName,filepath)
        })
}

// These views return the actual retained owner and inherited option
// objects needed by original subclass validation registration.
func(c *sourceSilFrontendConfig) ScopedSiliconSourceRoot() (*scallop.SourceScallopRoot,bool) {
    if !c.known() || c.projectName!="Silicon" { return nil,false }
    return c.root,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceIdeModeAdvanced() (*scallop.SourceScallopOption[bool],bool) {
    if !c.known() || c.projectName!="Silicon" || c.ideModeAdvanced==nil {
        return nil,false
    }
    return c.ideModeAdvanced,true
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceCounterexample() (*scallop.SourceScallopOption[CounterexampleModel],bool) {
    if !c.known() || c.projectName!="Silicon" || c.counterexample==nil {
        return nil,false
    }
    return c.counterexample,true
}

// Original subclass validateFileOpt uses this same inherited physical
// provider retained by the exact source superclass owner. The caller
// must register the deferred validation; this method is not demanded
// during source registration.
func(c *sourceSilFrontendConfig) ScopedSiliconSourceValidateFile(optionName,filepath string) (*scallop.SourceScallopValidationResult,bool) {
    if !c.known() || c.projectName!="Silicon" || c.sourceValidateFile==nil {
        return nil,false
    }
    return c.sourceValidateFile(optionName,filepath)
}
