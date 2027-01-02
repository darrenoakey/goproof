// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// first six deferred validation registrations. Actual inherited base
// source options and selected retained local options on the same root.
// No validation callback execution, parser invocation or solver call.
package silicon

import (
    "strconv"
    "unicode/utf8"

    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/silver"
)

type sourceDirectConfigValidationRefs struct {
    base *silver.ScopedSourceSiliconFrontendBaseConfig
    root *scallop.SourceScallopRoot
    final *sourceDirectSiliconConfigFinalOptions
    reporting *sourceDirectSiliconConfigReportingOptions
    parallel *sourceDirectSiliconConfigParallelOptions
    enums *sourceDirectSiliconConfigEnumOptions
    prover *sourceDirectSiliconConfigProverOptions
    executable *sourceDirectSiliconConfigExecutableOptions
    timeout *sourceDirectSiliconConfigTimeoutOptions
    ideModeAdvanced *scallop.SourceScallopOption[bool]
    counterexample *scallop.SourceScallopOption[silver.CounterexampleModel]
}

func newSourceDirectConfigValidationRefs(base *silver.ScopedSourceSiliconFrontendBaseConfig,final *sourceDirectSiliconConfigFinalOptions) (*sourceDirectConfigValidationRefs,bool) {
    if base==nil || final==nil || final.previous==nil ||
        final.previous.previous==nil || final.previous.previous.previous==nil ||
        final.previous.previous.previous.previous==nil ||
        final.previous.previous.previous.previous.previous==nil ||
        final.previous.previous.previous.previous.previous.previous==nil {
        return nil,false
    }
    root,known:=base.ScopedSiliconSourceRoot()
    if !known || root!=final.root() { return nil,false }
    ide,known:=base.ScopedSiliconSourceIdeModeAdvanced()
    if !known { return nil,false }
    counterexample,known:=base.ScopedSiliconSourceCounterexample()
    if !known { return nil,false }
    v:=&sourceDirectConfigValidationRefs{base:base,root:root,final:final,
        reporting:final.previous,ideModeAdvanced:ide,counterexample:counterexample}
    v.parallel=v.reporting.previous
    v.enums=v.parallel.previous
    v.prover=v.enums.previous
    v.executable=v.prover.previous
    v.timeout=v.executable.previous
    return v,true
}

func sourceDirectConfigValidationRight() (*scallop.SourceScallopValidationResult,bool) {
    return scallop.SourceScallopValidationRight(),true
}
func sourceDirectConfigValidationLeft(message string) (*scallop.SourceScallopValidationResult,bool) {
    return scallop.SourceScallopValidationLeft(message),true
}
func sourceDirectConfigSomeBool(value sourceoption.Option[bool],expected bool) bool {
    return value.IsDefined() && value.Get()==expected
}

// Scala2.13.18 Option.scala514bf506 Some case class and None case
// object; ScalaRunTime._toString55338e69 one represented String field.
// No general product/String conversion is assumed.
func sourceDirectConfigOptionStringText(value sourceoption.Option[string]) (string,bool) {
    if !value.Known() { return "",false }
    if value.IsEmpty() { return "None",true }
    text:=value.Get()
    if !utf8.ValidString(text) { return "",false }
    return "Some("+text+")",true
}

func registerSourceDirectConfigValidationPrefix(v *sourceDirectConfigValidationRefs,z3,cvc5 *sourceStdIOProverModuleWitness,api *sourceDirectZ3APIModuleWitness) bool {
    if v==nil || v.root==nil || !v.root.Known() || !z3.known() || !cvc5.known() || !api.known() {
        return false
    }
    root:=v.root

    // Original validateOpt(prover). Stable Some(name) alternatives
    // demand module fields only after Some match, in original order.
    if !scallop.SourceScallopValidateOpt1(root,v.final.prover,
        func(prover sourceoption.Option[string])(*scallop.SourceScallopValidationResult,bool){
            if !prover.Known() { return nil,false }
            if prover.IsDefined() {
                selected:=prover.Get()
                if !utf8.ValidString(selected) { return nil,false }
                name,known:=sourceDirectConfigStdIOName("Z3",z3)
                if !known { return nil,false }
                if selected==name { return sourceDirectConfigValidationRight() }
                name,known=sourceDirectConfigStdIOName("cvc5",cvc5)
                if !known { return nil,false }
                if selected==name { return sourceDirectConfigValidationRight() }
                name,known=sourceDirectConfigZ3APIName(api)
                if !known { return nil,false }
                if selected==name { return sourceDirectConfigValidationRight() }
            }
            // Original invalid-case interpolation retains Option and
            // makes independent repeated module field demands.
            current,known:=sourceDirectConfigOptionStringText(prover)
            if !known { return nil,false }
            expectedZ3,known:=sourceDirectConfigStdIOName("Z3",z3)
            if !known { return nil,false }
            expectedCvc5,known:=sourceDirectConfigStdIOName("cvc5",cvc5)
            if !known { return nil,false }
            expectedAPI,known:=sourceDirectConfigZ3APIName(api)
            if !known { return nil,false }
            return sourceDirectConfigValidationLeft("Unknown prover '"+current+"' provided. Expected one of "+
                expectedZ3+", "+expectedCvc5+", "+expectedAPI+".")
        }) { return false }

    if !scallop.SourceScallopValidateOpt1(root,v.timeout.timeout,
        func(timeout sourceoption.Option[int32])(*scallop.SourceScallopValidationResult,bool){
            if !timeout.Known() { return nil,false }
            if timeout.IsDefined() && timeout.Get()<0 {
                return sourceDirectConfigValidationLeft("Timeout must be non-negative, but "+
                    strconv.FormatInt(int64(timeout.Get()),10)+" was provided")
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.ideModeAdvanced,v.parallel.parallelizeBranches,
        func(ide,parallel sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !ide.Known() || !parallel.Known() { return nil,false }
            if sourceDirectConfigSomeBool(ide,false) || sourceDirectConfigSomeBool(parallel,false) {
                return sourceDirectConfigValidationRight()
            }
            if sourceDirectConfigSomeBool(ide,true) && sourceDirectConfigSomeBool(parallel,true) {
                in,known:=v.ideModeAdvanced.Name()
                if !known { return nil,false }
                pn,known:=v.parallel.parallelizeBranches.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+in+" is not supported in combination with "+pn)
            }
            // Original unexpected combination sys.error with tuple
            // formatting is outside this represented ordinary branch.
            return nil,false
        }) { return false }

    // Original validate(reportStateAfter) uses generated validate1,
    // including its first co-dependency callback.
    if !scallop.SourceScallopValidate1(root,v.parallel.reportStateAfter,
        func(n int32)(*scallop.SourceScallopValidationResult,bool){
            if n<=0 {
                name,known:=v.parallel.reportStateAfter.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+name+" must be positive, but "+
                    strconv.FormatInt(int64(n),10)+" was provided")
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.parallel.reportStateAfter,v.parallel.parallelizeBranches,
        func(report sourceoption.Option[int32],parallel sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !report.Known() || !parallel.Known() { return nil,false }
            if report.IsDefined() && sourceDirectConfigSomeBool(parallel,true) {
                rn,known:=v.parallel.reportStateAfter.Name()
                if !known { return nil,false }
                pn,known:=v.parallel.parallelizeBranches.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+rn+" is not supported in combination with "+pn)
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.timeout.disableNL,v.final.prover,
        func(disable sourceoption.Option[bool],prover sourceoption.Option[string])(*scallop.SourceScallopValidationResult,bool){
            if !disable.Known() || !prover.Known() { return nil,false }
            if sourceDirectConfigSomeBool(disable,true) {
                // Original guarded inequality to Some(Z3.name), then
                // independent short-circuited Some(Z3API.name).
                z3Name,known:=sourceDirectConfigStdIOName("Z3",z3)
                if !known { return nil,false }
                if prover.IsDefined() && prover.Get()==z3Name { return sourceDirectConfigValidationRight() }
                apiName,known:=sourceDirectConfigZ3APIName(api)
                if !known { return nil,false }
                if prover.IsDefined() && prover.Get()==apiName { return sourceDirectConfigValidationRight() }
                name,known:=v.timeout.disableNL.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+name+" is only supported with Z3")
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    // Next actual counterexample/moreCompleteExhale/exhaleModeOption
    // triple and subsequent maskHeapMode validations in original order.
    return true
}
