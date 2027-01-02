// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala f6a8ac73 7d9c58fb, literal source
// getters mapCache, exhaleMode/QP, dependencyAnalysisOptions and
// analyzeInfeasiblePaths. No cache, solver, or verification operation.
package silicon

import "gobra-direct/viper/deps/sourceoption"

// Original selected Some(_) && disableCaches() -> None; otherwise
// return the very same source Option, with no ordinary map projection.
func sourceDirectConfigMapCache[A any](o *sourceDirectSiliconConfigOwner,option sourceoption.Option[A])(sourceoption.Option[A],bool) {
    if !o.sourceComplete() || o.validations.prover==nil || !option.Known() { return sourceoption.Option[A]{},false }
    if option.IsDefined() {
        disabled,known:=o.validations.prover.disableCaches.Apply()
        if !known { return sourceoption.Option[A]{},false }
        if disabled { return sourceoption.None[A](),true }
    }
    return option,true
}

// Original singleton receiver guards, same source module identities
// already retained in the selected exhaleModeConverter source route.
func sourceDirectConfigExhaleGreedy()(ExhaleMode,bool) {
    if ExhaleModeObj==nil || Greedy==nil || ExhaleModeObj.Greedy!=Greedy { return nil,false }
    return ExhaleModeObj.Greedy,true
}
func sourceDirectConfigExhaleMoreComplete()(ExhaleMode,bool) {
    if ExhaleModeObj==nil || MoreComplete==nil || ExhaleModeObj.MoreComplete!=MoreComplete { return nil,false }
    return ExhaleModeObj.MoreComplete,true
}
func(o *sourceDirectSiliconConfigOwner) sourceExhaleMode()(ExhaleMode,bool) {
    if !o.sourceComplete() || o.validations.enums==nil || o.validations.prover==nil { return nil,false }
    return o.exhaleMode.GetQualified(func()(ExhaleMode,bool){
        defined,known:=o.validations.enums.exhaleModeOption.IsDefined()
        if !known { return nil,false }
        // Original independent apply demand after isDefined.
        if defined { return o.validations.enums.exhaleModeOption.Apply() }
        complete,known:=o.validations.prover.moreCompleteExhale.Apply()
        if !known { return nil,false }
        if complete { return sourceDirectConfigExhaleMoreComplete() }
        return sourceDirectConfigExhaleGreedy()
    },func(v ExhaleMode)bool{return v!=nil})
}
func(o *sourceDirectSiliconConfigOwner) sourceExhaleModeQP()(ExhaleMode,bool) {
    if !o.sourceComplete() || o.validations.enums==nil { return nil,false }
    return o.exhaleModeQP.GetQualified(func()(ExhaleMode,bool){
        defined,known:=o.validations.enums.exhaleModeOptionQP.IsDefined()
        if !known { return nil,false }
        if defined { return o.validations.enums.exhaleModeOptionQP.Apply() }
        return sourceDirectConfigExhaleMoreComplete()
    },func(v ExhaleMode)bool{return v!=nil})
}

// Original case-class companion receiver is accessed before option
// argument demand. Actual source module owner is mandatory.
// DependencyAnalysisOptions.scala c24cca59, retained constructor6a44dd0a.
func(o *sourceDirectSiliconConfigOwner) sourceDependencyAnalysisOptions(module func()bool)(*DependencyAnalysisOptions,bool) {
    if !o.sourceComplete() { return nil,false }
    return o.dependencyAnalysisOptions.GetQualified(func()(*DependencyAnalysisOptions,bool){
        if module==nil || !module() { return nil,false }
        debugging,known:=o.final.enableDependencyAnalysisDebugging.Apply()
        if !known { return nil,false }
        return NewDependencyAnalysisOptions(debugging),true
    },func(v *DependencyAnalysisOptions)bool{return v!=nil})
}

func(o *sourceDirectSiliconConfigOwner) sourceAnalyzeInfeasiblePaths()(bool,bool) {
    if !o.sourceComplete() { return false,false }
    return o.analyzeInfeasiblePaths.GetQualified(func()(bool,bool){
        // Original dependencyAnalysis.isDefined && !disableInfeasiblePaths().
        defined,known:=o.final.dependencyAnalysis.IsDefined()
        if !known { return false,false }
        enabled:=false
        if defined {
            disabled,known:=o.final.disableInfeasiblePaths.Apply()
            if !known { return false,false }
            enabled=!disabled
        }
        o.analyzeInfeasiblePathsKnown=true
        return enabled,true
    },func(bool)bool{return o.analyzeInfeasiblePathsKnown})
}
