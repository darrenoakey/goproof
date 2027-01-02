// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala7d9c58fb actual typed getters and
// selected Main/FunctionData/FunctionsSupporter/State/Decider source
// consumer callback signatures. No ordinary rt.Option projection.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)

// Only source-aware callers can obtain the exact completed subclass
// identity, after actual source lazy-field bindings and guards. Ordinary
// native constructor, parser and unqualified Option/Map fields are not
// used. No public/frontend activation occurs in this source helper.
func sourceDirectNativeConfigValue(o *sourceDirectSiliconConfigOwner,w *sourceDirectConfigNativeBindingEffects)(*Config,bool) {
    if !o.sourceBindExistingNativeLazyFields(w) { return nil,false }
    owner,known:=sourceDirectNativeConfigOwner(o.native)
    if !known || owner!=o { return nil,false }
    return o.native,true
}

// Existing FunctionData and FunctionsSupporter source witnesses require
// actual ScallopOption pointers, not a wrapper or newly allocated cell.
func sourceDirectConfigEnableDebuggingOption(c *Config)(*scallop.SourceScallopOption[bool],bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known || owner.final.enableDebugging==nil { return nil,false }
    return owner.final.enableDebugging,true
}
func sourceDirectConfigMaskOption(c *Config)(*scallop.SourceScallopOption[bool],bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known || owner.validations.prover==nil { return nil,false }
    return owner.validations.prover.sourceMaskHeapMode()
}

func sourceDirectConfigExhaleModeValue(c *Config,qp bool)(ExhaleMode,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return nil,false }
    if qp { return owner.sourceExhaleModeQP() }
    return owner.sourceExhaleMode()
}
func sourceDirectConfigMoreJoinsOption(c *Config)(sourceoption.Option[*rt.EnumValue],bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known || owner.validations.enums==nil { return sourceoption.Option[*rt.EnumValue]{},false }
    return owner.validations.enums.moreJoins.ToOption()
}
func sourceDirectConfigCounterexampleSupplied(c *Config)(bool,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return false,false }
    option,known:=owner.base.ScopedSiliconSourceCounterexample()
    if !known { return false,false }
    return option.IsSupplied()
}
func sourceDirectConfigUnsafeWildcardOptimization(c *Config)(bool,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known || owner.validations.enums==nil { return false,false }
    return owner.validations.enums.unsafeWildcardOptimization.Apply()
}
func sourceDirectConfigRespectFunctionPrePermAmounts(c *Config)(bool,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return false,false }
    option,known:=owner.base.ScopedSiliconSourceRespectFunctionPrePermAmounts()
    if !known { return false,false }
    return option.Apply()
}
func sourceDirectConfigDebugValue(c *Config)(bool,bool) {
    option,known:=sourceDirectConfigEnableDebuggingOption(c)
    if !known { return false,false }
    return option.Apply()
}
func sourceDirectConfigPushTimeout(c *Config)(sourceoption.Option[int32],bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return sourceoption.Option[int32]{},false }
    return owner.validations.timeout.pushTimeout.ToOption()
}
