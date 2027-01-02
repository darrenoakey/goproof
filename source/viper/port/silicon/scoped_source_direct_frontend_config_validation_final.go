// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb:
// final four inherited File and eight dependency/UNSAT validation
// registrations. Same actual superclass and retained Locale owner.
// Deferred source callbacks only, no physical validation or operation.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

func sourceDirectConfigRegisterFileValidation(v *sourceDirectConfigValidationRefs,option *scallop.SourceScallopOption[string]) bool {
    // Original inherited validateFileOpt(option) registers validateOpt.
    return scallop.SourceScallopValidateOpt1(v.root,option,
        func(path sourceoption.Option[string])(*scallop.SourceScallopValidationResult,bool){
            if !path.Known() { return nil,false }
            if path.IsEmpty() { return sourceDirectConfigValidationRight() }
            filepath:=path.Get()
            name,known:=option.Name()
            if !known { return nil,false }
            return v.base.ScopedSiliconSourceValidateFile(name,filepath)
        })
}

func registerSourceDirectConfigFinalValidations[L any](v *sourceDirectConfigValidationRefs,locale *sourceDirectDefaultLocaleOwner[L],z3 *sourceStdIOProverModuleWitness) bool {
    if v==nil || v.root==nil || !v.root.Known() || v.timeout==nil ||
        v.timeout.previous==nil || locale==nil || locale.self!=locale ||
        v.timeout.previous.localeOwner!=locale || !z3.known() {
        return false
    }
    root:=v.root

    // Original four file validations in sequence. mapAxiomatizationFile
    // is deliberately absent, as in the pinned source.
    if !sourceDirectConfigRegisterFileValidation(v,v.parallel.logConfig) { return false }
    if !sourceDirectConfigRegisterFileValidation(v,v.reporting.setAxiomatizationFile) { return false }
    if !sourceDirectConfigRegisterFileValidation(v,v.reporting.multisetAxiomatizationFile) { return false }
    if !sourceDirectConfigRegisterFileValidation(v,v.reporting.sequenceAxiomatizationFile) { return false }

    if !scallop.SourceScallopValidate2(root,v.final.dependencyAnalysis,v.parallel.parallelizeBranches,
        func(dam sourceoption.Option[string],parallel sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !dam.Known() || !parallel.Known() { return nil,false }
            if sourceDirectConfigSomeBool(parallel,true) && dam.IsDefined() {
                dn,known:=v.final.dependencyAnalysis.Name()
                if !known { return nil,false }
                pn,known:=v.parallel.parallelizeBranches.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+dn+" is not supported in combination with "+pn)
            }
            if sourceDirectConfigSomeBool(parallel,false) { return sourceDirectConfigValidationRight() }
            // Original non-exhaustive pattern: no fallback Right for
            // None/Some(true) or unknown missing Boolean; MatchError held.
            return nil,false
        }) { return false }

    mask,known:=v.prover.sourceMaskHeapMode()
    if !known { return false }
    if !scallop.SourceScallopValidate2(root,v.final.dependencyAnalysis,mask,
        func(dam sourceoption.Option[string],mode sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !dam.Known() || !mode.Known() { return nil,false }
            if sourceDirectConfigSomeBool(mode,true) && dam.IsDefined() {
                dn,known:=v.final.dependencyAnalysis.Name()
                if !known { return nil,false }
                mn,known:=sourceDirectConfigMaskName(v)
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+dn+" is not supported in combination with "+mn)
            }
            if sourceDirectConfigSomeBool(mode,false) { return sourceDirectConfigValidationRight() }
            // Original non-exhaustive pattern, exception category held.
            return nil,false
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.final.dependencyAnalysis,v.prover.assertionMode,
        func(dam sourceoption.Option[string],mode sourceoption.Option[AssertionMode])(*scallop.SourceScallopValidationResult,bool){
            if !dam.Known() || !mode.Known() { return nil,false }
            if dam.IsEmpty() { return sourceDirectConfigValidationRight() }
            if mode.IsDefined() {
                if AssertionModeObj==nil || PushPop==nil || AssertionModeObj.PushPop!=PushPop {
                    return nil,false
                }
                if mode.Get()==AssertionModeObj.PushPop { return sourceDirectConfigValidationRight() }
            }
            dn,known:=v.final.dependencyAnalysis.Name()
            if !known { return nil,false }
            an,known:=v.prover.assertionMode.Name()
            if !known { return nil,false }
            return sourceDirectConfigValidationLeft("Option "+dn+" is only supported in combination with "+an+" PushPop")
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.executable.rawProverArgs,v.final.dependencyAnalysis,
        func(args,dam sourceoption.Option[string])(*scallop.SourceScallopValidationResult,bool){
            if !args.Known() || !dam.Known() { return nil,false }
            if dam.IsEmpty() { return sourceDirectConfigValidationRight() }
            if args.IsDefined() && dam.IsDefined() {
                text:=args.Get()
                proof,known:=locale.sourceConfigLowerContains(text,"proof=true")
                if !known { return nil,false }
                if proof {
                    // Original independently repeated no-arg
                    // toLowerCase demand, short-circuited by proof.
                    core,known:=locale.sourceConfigLowerContains(text,"unsat-core=true")
                    if !known { return nil,false }
                    if core { return sourceDirectConfigValidationRight() }
                }
            }
            dn,known:=v.final.dependencyAnalysis.Name()
            if !known { return nil,false }
            an,known:=v.executable.rawProverArgs.Name()
            if !known { return nil,false }
            return sourceDirectConfigValidationLeft("Option "+dn+" requires "+an+" with \"proof=true unsat-core=true\"")
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.executable.rawProverArgs,v.final.enableUnsatCores,
        func(args sourceoption.Option[string],cores sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !args.Known() || !cores.Known() { return nil,false }
            if args.IsDefined() && sourceDirectConfigSomeBool(cores,true) {
                core,known:=locale.sourceConfigLowerContains(args.Get(),"unsat-core=true")
                if !known { return nil,false }
                if core { return sourceDirectConfigValidationRight() }
            }
            if sourceDirectConfigSomeBool(cores,true) {
                cn,known:=v.final.enableUnsatCores.Name()
                if !known { return nil,false }
                an,known:=v.executable.rawProverArgs.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Option "+cn+" requires "+an+" with \"unsat-core=true\"")
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.final.prover,v.final.enableUnsatCores,
        func(prover sourceoption.Option[string],cores sourceoption.Option[bool])(*scallop.SourceScallopValidationResult,bool){
            if !prover.Known() || !cores.Known() { return nil,false }
            if sourceDirectConfigSomeBool(cores,true) {
                name,known:=sourceDirectConfigStdIOName("Z3",z3)
                if !known { return nil,false }
                if !prover.IsDefined() || prover.Get()!=name {
                    cn,known:=v.final.enableUnsatCores.Name()
                    if !known { return nil,false }
                    // Original independent name demand in message.
                    expected,known:=sourceDirectConfigStdIOName("Z3",z3)
                    if !known { return nil,false }
                    return sourceDirectConfigValidationLeft("Option "+cn+" is only supported with "+expected)
                }
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.final.prover,v.final.dependencyAnalysis,
        func(prover,dam sourceoption.Option[string])(*scallop.SourceScallopValidationResult,bool){
            if !prover.Known() || !dam.Known() { return nil,false }
            // Original guard first !p.contains(Z3.name), even when
            // dam is empty, before short-circuiting dam.isDefined.
            name,known:=sourceDirectConfigStdIOName("Z3",z3)
            if !known { return nil,false }
            if (!prover.IsDefined() || prover.Get()!=name) && dam.IsDefined() {
                expected,known:=sourceDirectConfigStdIOName("Z3",z3)
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("Dependency analysis is only supported with "+expected)
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    if !scallop.SourceScallopValidate2(root,v.final.disableInfeasiblePaths,v.final.dependencyAnalysis,
        func(disable sourceoption.Option[bool],dam sourceoption.Option[string])(*scallop.SourceScallopValidationResult,bool){
            if !disable.Known() || !dam.Known() { return nil,false }
            if sourceDirectConfigSomeBool(disable,true) && dam.IsEmpty() {
                in,known:=v.final.disableInfeasiblePaths.Name()
                if !known { return nil,false }
                dn,known:=v.final.dependencyAnalysis.Name()
                if !known { return nil,false }
                return sourceDirectConfigValidationLeft("The "+in+" is currently only supported in combination with "+dn)
            }
            return sourceDirectConfigValidationRight()
        }) { return false }

    // All original subclass validation registrations complete.
    // Final verify() must be invoked only by the actual selected
    // Config constructor with its source reflection/onError owner.
    return true
}
