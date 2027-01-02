// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala 7d9c58fb actual source option/lazy
// fields on the same concrete subclass identity. No native option
// projection or selected frontend dispatch is provided by this binding.
package silicon

import "gobra-direct/viper/deps/scallop"

// Actual original companion/class witnesses retained by the existing
// saturation source lazy fields. These are not demanded during binding.
type sourceDirectConfigNativeBindingEffects struct {
    self *sourceDirectConfigNativeBindingEffects
    timeoutCompanion,mathMaxClass,dependencyOptionsCompanion func()bool
}
func newSourceDirectConfigNativeBindingEffects(timeoutCompanion,mathMaxClass,dependencyOptionsCompanion func()bool)(*sourceDirectConfigNativeBindingEffects,bool) {
    if timeoutCompanion==nil || mathMaxClass==nil || dependencyOptionsCompanion==nil { return nil,false }
    w:=&sourceDirectConfigNativeBindingEffects{timeoutCompanion:timeoutCompanion,mathMaxClass:mathMaxClass,dependencyOptionsCompanion:dependencyOptionsCompanion}
    w.self=w
    return w,true
}

// Internal source-only attachment. The actual *Config is the single
// object allocated at the beginning of the original selected constructor,
// not a separately allocated native projection. Attach all existing
// qualified source lazy field consumers to that reciprocal owner.
// No ordinary getter or native identity is returned here.
func(o *sourceDirectSiliconConfigOwner) sourceBindExistingNativeLazyFields(w *sourceDirectConfigNativeBindingEffects) bool {
    if !o.sourceComplete() || w==nil || w.self!=w || w.timeoutCompanion==nil || w.mathMaxClass==nil || w.dependencyOptionsCompanion==nil { return false }
    c:=o.native
    if c==nil || c.sourceDirect!=o || c.parser!=nil || c.SilFrontendConfigBase!=nil { return false }
    if o.nativeBinding!=nil {
        return o.nativeBinding==w && c.sourceFlyweight.known(c) &&
            c.sourceSaturation.known(c) && c.sourceDependency.known(c)
    }
    if c.sourceFlyweight!=nil || c.sourceSaturation!=nil || c.sourceDependency!=nil ||
        c.defaultProverSaturationTimeoutWeights!=o.validations.timeout.defaultProverSaturationTimeoutWeights { return false }
    // These are retained descriptor getters, not value demands.
    if _,known:=o.sourceProverOption(); !known { return false }
    if _,known:=o.sourceDependencyAnalysisOption(); !known { return false }
    if _,known:=o.sourceSaturationWeightsOption(); !known { return false }
    if _,known:=o.sourceSaturationTimeoutOption(); !known { return false }
    owns:=func(candidate *Config)bool{
        return candidate==c && o.sourceComplete() && o.native==candidate && candidate.sourceDirect==o
    }
    flyweight:=&sourceConfigFlyweightWitness{
        config:c,owner:owns,
        prover:func(candidate *Config)(*scallop.SourceScallopOption[string],bool){
            if !owns(candidate) { return nil,false }
            return o.sourceProverOption()
        },
    }
    flyweight.self=flyweight
    saturation:=&sourceConfigSaturationWitness{
        config:c,owner:owns,timeoutCompanion:w.timeoutCompanion,mathMaxClass:w.mathMaxClass,
        weights:func(candidate *Config)(*scallop.SourceScallopOption[*ProverSaturationTimeoutWeights],bool){
            if !owns(candidate) { return nil,false }
            return o.sourceSaturationWeightsOption()
        },
        timeout:func(candidate *Config)(*scallop.SourceScallopOption[int32],bool){
            if !owns(candidate) { return nil,false }
            return o.sourceSaturationTimeoutOption()
        },
    }
    saturation.self=saturation
    dependency:=&sourceConfigDependencyWitness{
        config:c,owner:owns,
        option:func(candidate *Config)(*scallop.SourceScallopOption[string],bool){
            if !owns(candidate) { return nil,false }
            return o.sourceDependencyAnalysisOption()
        },
    }
    dependency.self=dependency
    if !sourceRetainConfigFlyweight(c,flyweight) { return false }
    if !sourceRetainConfigSaturation(c,saturation) { return false }
    if !sourceRetainConfigDependency(c,dependency) { return false }
    o.nativeBinding=w
    return true
}
