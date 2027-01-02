// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala f6a8ac73 7d9c58fb retained source
// option getters used by the existing source lazy field consumers.
// The native *Config projection is not yet authorized or activated.
package silicon

import "gobra-direct/viper/deps/scallop"

// A constructor graph before final verify() is not a completed Config.
// All these views return the original retained option identity; none
// accesses or converts an option value or constructs a replacement.
func(o *sourceDirectSiliconConfigOwner) sourceComplete() bool {
    if o==nil || o.self!=o || o.native==nil || o.native.sourceDirect!=o || !o.complete || o.base==nil || o.final==nil || o.validations==nil ||
        o.validations.base!=o.base || o.validations.final!=o.final || o.validations.timeout==nil { return false }
    root,known:=o.base.ScopedSiliconSourceRoot()
    return known && root==o.validations.root && root==o.final.root()
}
func(o *sourceDirectSiliconConfigOwner) sourceProverOption()(*scallop.SourceScallopOption[string],bool) {
    if !o.sourceComplete() || o.final.prover==nil { return nil,false }
    return o.final.prover,true
}
func(o *sourceDirectSiliconConfigOwner) sourceDependencyAnalysisOption()(*scallop.SourceScallopOption[string],bool) {
    if !o.sourceComplete() || o.final.dependencyAnalysis==nil { return nil,false }
    return o.final.dependencyAnalysis,true
}
func(o *sourceDirectSiliconConfigOwner) sourceSaturationWeightsOption()(*scallop.SourceScallopOption[*ProverSaturationTimeoutWeights],bool) {
    if !o.sourceComplete() || o.validations.timeout.rawProverSaturationTimeoutWeights==nil { return nil,false }
    return o.validations.timeout.rawProverSaturationTimeoutWeights,true
}
func(o *sourceDirectSiliconConfigOwner) sourceSaturationTimeoutOption()(*scallop.SourceScallopOption[int32],bool) {
    if !o.sourceComplete() || o.validations.timeout.proverSaturationTimeout==nil { return nil,false }
    return o.validations.timeout.proverSaturationTimeout,true
}
