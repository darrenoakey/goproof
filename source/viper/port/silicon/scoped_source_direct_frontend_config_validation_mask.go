// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// next ten deferred validation registrations. Actual first lazy
// simplifyOnConsume then maskHeapMode demand, no validation execution.
package silicon

import (
    "strconv"

    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/silver"
)

func sourceDirectConfigMaskName(v *sourceDirectConfigValidationRefs) (string,bool) {
    mask,known:=v.prover.sourceMaskHeapMode()
    if !known { return "",false }
    return mask.Name()
}

// Only for the original exact mask compatibility registration
// occurrences below. The second option is the original lazy getter,
// independently demanded at every actual registration.
func sourceDirectConfigRegisterMaskCompatibility[A any](v *sourceDirectConfigValidationRefs,option *scallop.SourceScallopOption[A],matches func(sourceoption.Option[A])bool,message string) bool {
    if matches==nil { return false }
    mask,known:=v.prover.sourceMaskHeapMode()
    if !known { return false }
    return scallop.SourceScallopValidate2(v.root,option,mask,
        func(value sourceoption.Option[A],mode sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !value.Known() || !mode.Known() { return nil,false }
            if matches(value) && sourceDirectConfigSomeBool(mode,true) {
                name,known:=option.Name()
                if !known { return nil,false }
                maskName,known:=sourceDirectConfigMaskName(v)
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+name+message+maskName)
            }
            return sourceDirectConfigValidationRight()
        })
}

func sourceDirectConfigRegisterMaskValidations(v *sourceDirectConfigValidationRefs,state *sourceDirectConfigEnumWitness) bool {
    if v==nil || v.root==nil || !v.root.Known() || !state.known() { return false }
    root:=v.root

    // Original validateOpt(counterexample,moreCompleteExhale,exhaleModeOption).
    if !scallop.SourceScallopValidateOpt3(root,v.counterexample,v.prover.moreCompleteExhale,v.enums.exhaleModeOption,
        func(counterexample sourceoption.Option[silver.CounterexampleModel],complete sourceoption.Option[bool],mode sourceoption.Option[ExhaleMode])(*scallop.SourceScallopValidationResult,bool){
            if !counterexample.Known() || !complete.Known() || !mode.Known() {
                return nil,false
            }
            requiresComplete:=counterexample.IsDefined() && sourceDirectConfigSomeBool(complete,false) && mode.IsEmpty()
            if !requiresComplete && counterexample.IsDefined() && complete.IsDefined() && mode.IsDefined() {
                // Original second stable selected Greedy alternative.
                if ExhaleModeObj==nil || Greedy==nil || ExhaleModeObj.Greedy!=Greedy {
                    return nil,false
                }
                requiresComplete=mode.Get()==ExhaleModeObj.Greedy
            }
            if requiresComplete {
                cn,known:=v.counterexample.Name()
                if !known { return nil,false }
                mn,known:=v.enums.exhaleModeOption.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+cn+" requires setting "+
                    mn+" to 1 (more complete exhale)")
            }
            if sourceDirectConfigSomeBool(complete,true) && mode.IsDefined() {
                if ExhaleModeObj==nil || MoreComplete==nil ||
                    ExhaleModeObj.MoreComplete!=MoreComplete { return nil,false }
                if mode.Get()!=ExhaleModeObj.MoreComplete {
                    cn,known:=v.prover.moreCompleteExhale.Name()
                    if !known { return nil,false }
                    mn,known:=v.enums.exhaleModeOption.Name()
                    if !known { return nil,false }
                    return sourceDirectConfigValidationLeft("Contradictory values given for options "+cn+" and "+mn)
                }
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    // Original registration arguments demand simplifyOnConsume first,
    // then maskHeapMode (both lazy option declarations).
    simplify,known:=v.prover.sourceSimplifyOnConsume()
    if !known { return false }
    mask,known:=v.prover.sourceMaskHeapMode()
    if !known { return false }
    if !scallop.SourceScallopValidate2(root,simplify,mask,
        func(simplifyValue,maskValue sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !simplifyValue.Known() || !maskValue.Known() { return nil,false }
            if sourceDirectConfigSomeBool(simplifyValue,true) {
                if sourceDirectConfigSomeBool(maskValue,true) {
                    return sourceDirectConfigValidationRight()
                }
                original,known:=v.prover.sourceSimplifyOnConsume()
                if !known { return nil,false }
                sn,known:=original.Name()
                if !known { return nil,false }
                mn,known:=sourceDirectConfigMaskName(v)
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+sn+" is only supported in combination with "+mn)
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !sourceDirectConfigRegisterMaskCompatibility(v,v.counterexample,
        func(x sourceoption.Option[silver.CounterexampleModel])bool{return x.IsDefined()},
        " is not supported in combination with ") { return false }
    if !sourceDirectConfigRegisterMaskCompatibility(v,v.enums.exhaleModeOption,
        func(x sourceoption.Option[ExhaleMode])bool{return x.IsDefined()},
        " is not supported in combination with ") { return false }
    if !sourceDirectConfigRegisterMaskCompatibility(v,v.enums.exhaleModeOptionQP,
        func(x sourceoption.Option[ExhaleMode])bool{return x.IsDefined()},
        " is not supported in combination with ") { return false }
    if !sourceDirectConfigRegisterMaskCompatibility(v,v.prover.moreCompleteExhale,
        func(x sourceoption.Option[bool])bool{return sourceDirectConfigSomeBool(x,true)},
        " is not supported in combination with ") { return false }
    if !sourceDirectConfigRegisterMaskCompatibility(v,v.final.enableDebugging,
        func(x sourceoption.Option[bool])bool{return sourceDirectConfigSomeBool(x,true)},
        " is not supported in combination with ") { return false }
    if !sourceDirectConfigRegisterMaskCompatibility(v,v.prover.enablePredicateTriggersOnInhale,
        func(x sourceoption.Option[bool])bool{return sourceDirectConfigSomeBool(x,true)},
        " has no effect in combination with ") { return false }

    // Original stateConsolidationMode guard evaluates Default from
    // the actual retained source enum only in Some/Some(true).
    mask,known=v.prover.sourceMaskHeapMode()
    if !known { return false }
    if !scallop.SourceScallopValidate2(root,v.enums.stateConsolidationMode,mask,
        func(mode sourceoption.Option[*rt.EnumValue],maskValue sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !mode.Known() || !maskValue.Known() { return nil,false }
            if mode.IsDefined() && sourceDirectConfigSomeBool(maskValue,true) {
                m,known:=sourceDirectConfigEnumAccess("StateConsolidationMode",state)
                if !known { return nil,false }
                defaultMode,known:=m.sourceField(1)
                if !known { return nil,false }
                if mode.Get()!=defaultMode {
                    name,known:=v.enums.stateConsolidationMode.Name()
                    if !known { return nil,false }
                    maskName,known:=sourceDirectConfigMaskName(v)
                    if !known { return nil,false }
                    return sourceDirectConfigValidationLeft("Option "+name+" is not supported in combination with "+maskName)
                }
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !scallop.SourceScallopValidateOpt1(root,v.parallel.numberOfParallelVerifiers,
        func(count sourceoption.Option[int32])(*scallop.SourceScallopValidationResult,bool){
            if !count.Known() { return nil,false }
            if count.IsDefined() && count.Get()<=0 {
                return sourceDirectConfigValidationLeft("Number of parallel verifiers must be positive, but "+
                    strconv.FormatInt(int64(count.Get()),10)+" was provided")
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    // Original validateFileOpt four registrations next, then dependency
    // analysis validations; actual File/locale providers remain held.
    return true
}
