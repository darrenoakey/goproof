// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// consecutive timeout/weights/related option declarations after logger.
// The source typed Int converter remains int32. No native int witness
// coercion, actual parse, solver use, file/path operations or owner mark.
package silicon

import (
    "math"

    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

type sourceDirectSiliconConfigTimeoutOptions struct {
    previous *sourceDirectSiliconConfigLogPropsOptions
    timeout,assertTimeout,checkTimeout *scallop.SourceScallopOption[int32]
    disableNL *scallop.SourceScallopOption[bool]
    proverSaturationTimeout,pushTimeout *scallop.SourceScallopOption[int32]
    defaultProverSaturationTimeoutWeights *ProverSaturationTimeoutWeights
    rawProverSaturationTimeoutWeights *scallop.SourceScallopOption[*ProverSaturationTimeoutWeights]
    proverEnableTimeBounds *scallop.SourceScallopOption[bool]
    z3ResourcesPerMillisecond,cvc5ResourcesPerMillisecond *scallop.SourceScallopOption[int32]
    proverRandomizeSeeds *scallop.SourceScallopOption[bool]
    tempDirectory *scallop.SourceScallopOption[string]
    enableTempDirectory *scallop.SourceScallopOption[bool]
}

func sourceDirectSiliconConfigIntOption(root *scallop.SourceScallopRoot,name,descr string,defaultValue func()(sourceoption.Option[int32],bool)) (*scallop.SourceScallopOption[int32],bool) {
    conv,known:=root.IntConverter()
    if !known { return nil,false }
    return scallop.SourceScallopExplicitOption(root,name,0,descr,defaultValue,
        func(int32)(bool,bool){return true,true},false,"arg",false,true,conv)
}
func sourceDirectSiliconConfigIntDefault(value int32) func()(sourceoption.Option[int32],bool) {
    return func()(sourceoption.Option[int32],bool){return sourceoption.Some(value),true}
}
func sourceDirectSiliconConfigIntAbsent() (sourceoption.Option[int32],bool) {
    return sourceoption.None[int32](),true
}
func sourceDirectSiliconConfigStringOption(root *scallop.SourceScallopRoot,name,descr string,defaultValue func()(sourceoption.Option[string],bool)) (*scallop.SourceScallopOption[string],bool) {
    conv,known:=root.StringConverter()
    if !known { return nil,false }
    return scallop.SourceScallopExplicitOption(root,name,0,descr,defaultValue,
        func(string)(bool,bool){return true,true},false,"arg",false,true,conv)
}

// The original description interpolates the five eager case-class
// default fields. Only those exact values are admitted here; Java Float
// canonical decimal strings for 1, .5, .4 and zero are fixed (jdk-21+35
// Float.java 7eb7cc58). General Float formatting remains unqualified.
func sourceDirectSiliconConfigDefaultWeightsDescription(w *ProverSaturationTimeoutWeights) (string,bool) {
    if !sourceSaturationWeightsKnown(w) { return "",false }
    if math.Float32bits(w.AfterPreamble())!=math.Float32bits(1) { return "",false }
    if math.Float32bits(w.AfterContract())!=math.Float32bits(0.5) { return "",false }
    if math.Float32bits(w.AfterUnfold())!=math.Float32bits(0.4) { return "",false }
    if math.Float32bits(w.AfterInhale())!=math.Float32bits(0) { return "",false }
    if math.Float32bits(w.BeforeRepetition())!=math.Float32bits(0) { return "",false }
    return "Weights used to compute the effective timeout for the prover's state saturation "+
        "calls, which are made at various points during a symbolic execution. The effective"+
        " timeouts for a particular saturation call is computed by multiplying the "+
        "corresponding weight with the base timeout for saturation calls. "+
        "Defaults to the following weights:\n"+
        "    after program preamble: 1.0\n"+
        "    after inhaling a method's or function's precondition: 0.5\n"+
        "    after unfold: 0.4\n"+
        "    after inhale (including inhaling a callee's postcondition or a loop invariant): 0.0\n"+
        "    before repeated prover queries: 0.0\n"+
        "Weights must be non-negative, a weight of 0 disables the corresponding saturation "+
        "call and a minimal timeout of 10ms is enforced.",true
}

func newSourceDirectSiliconConfigTimeoutOptions(previous *sourceDirectSiliconConfigLogPropsOptions) (*sourceDirectSiliconConfigTimeoutOptions,bool) {
    if previous==nil || previous.logLevel==nil || previous.logger==nil ||
        previous.previous==nil || previous.previous.root==nil || !previous.previous.root.Known() ||
        previous.previous.converters==nil || previous.previous.converters.saturationTimeoutWeights==nil {
        return nil,false
    }
    root:=previous.previous.root
    v:=&sourceDirectSiliconConfigTimeoutOptions{previous:previous}
    var known bool
    v.timeout,known=sourceDirectSiliconConfigIntOption(root,"timeout",
        "Time out after approx. n seconds. The timeout is for the whole verification, "+
        "not per method or proof obligation (default: 0, i.e. no timeout).",sourceDirectSiliconConfigIntDefault(0))
    if !known { return nil,false }
    v.assertTimeout,known=sourceDirectSiliconConfigIntOption(root,"assertTimeout",
        "Timeout (in ms) per SMT solver assertion (default: 0, i.e. no timeout). ",sourceDirectSiliconConfigIntAbsent)
    if !known { return nil,false }
    v.checkTimeout,known=sourceDirectSiliconConfigIntOption(root,"checkTimeout",
        "Timeout (in ms) per SMT solver check. Solver checks differ from solver asserts "+
        "in that a failing assert always yields a verification error whereas a failing "+
        "check doesn't, at least not directly. However, failing checks might result in "+
        "performance degradation, e.g. when a dead program path is nevertheless explored, "+
        "and indirectly in verification failures due to incompletenesses, e.g. when "+
        "the held permission amount is too coarsely underapproximated (default: 10). ",sourceDirectSiliconConfigIntDefault(10))
    if !known { return nil,false }
    v.disableNL,known=sourceDirectSiliconConfigFalseFlag(root,"disableNL",
        "Disable non-linear integer arithmetic when using Z3")
    if !known { return nil,false }
    v.proverSaturationTimeout,known=sourceDirectSiliconConfigIntOption(root,"proverSaturationTimeout",
        "Timeout (in ms) used for the prover's state saturation calls (default: 100). "+
        "A timeout of 0 disables all saturation checks.",sourceDirectSiliconConfigIntDefault(100))
    if !known { return nil,false }
    v.pushTimeout,known=sourceDirectSiliconConfigIntOption(root,"pushTimeout",
        "Timeout (in ms) per push operation in the SMT solver. (default: 0, i.e. no timeout). ",sourceDirectSiliconConfigIntDefault(0))
    if !known { return nil,false }
    // Original eager companion default after pushTimeout; later lazy
    // rawCombined and object proverSaturationTimeouts do not force here.
    v.defaultProverSaturationTimeoutWeights,known=sourceNewSaturationWeights(1,0.5,0.4,0,0)
    if !known { return nil,false }
    description,known:=sourceDirectSiliconConfigDefaultWeightsDescription(v.defaultProverSaturationTimeoutWeights)
    if !known { return nil,false }
    v.rawProverSaturationTimeoutWeights,known=scallop.SourceScallopExplicitOption(root,"proverSaturationTimeoutWeights",0,
        description,
        func()(sourceoption.Option[*ProverSaturationTimeoutWeights],bool){
            if !sourceSaturationWeightsKnown(v.defaultProverSaturationTimeoutWeights) {
                return sourceoption.Option[*ProverSaturationTimeoutWeights]{},false
            }
            return sourceoption.Some(v.defaultProverSaturationTimeoutWeights),true
        },
        func(*ProverSaturationTimeoutWeights)(bool,bool){return true,true},
        false,"arg",false,true,previous.previous.converters.saturationTimeoutWeights)
    if !known { return nil,false }
    v.proverEnableTimeBounds,known=sourceDirectSiliconConfigFalseFlag(root,"proverEnableTimeBounds",
        "Use timeouts instead of prover's resource bounds")
    if !known { return nil,false }
    v.z3ResourcesPerMillisecond,known=sourceDirectSiliconConfigIntOption(root,"z3ResourcesPerMillisecond",
        "Z3 resources per milliseconds. Is used to convert timeouts to resource bounds.",sourceDirectSiliconConfigIntDefault(10000))
    if !known { return nil,false }
    v.cvc5ResourcesPerMillisecond,known=sourceDirectSiliconConfigIntOption(root,"cvc5ResourcesPerMillisecond",
        "CVC5 resources per milliseconds. Is used to convert timeouts to resource bounds.",sourceDirectSiliconConfigIntDefault(50))
    if !known { return nil,false }
    v.proverRandomizeSeeds,known=sourceDirectSiliconConfigFalseFlag(root,"proverRandomizeSeeds",
        "Set various random seeds of the prover to random values")
    if !known { return nil,false }
    v.tempDirectory,known=sourceDirectSiliconConfigStringOption(root,"tempDirectory",
        "Path to which all temporary data will be written (default: ./tmp)",
        func()(sourceoption.Option[string],bool){return sourceoption.Some("./tmp"),true})
    if !known { return nil,false }
    v.enableTempDirectory,known=sourceDirectSiliconConfigFalseFlag(root,"enableTempDirectory",
        "Enable the creation of temporary directory to log prover interactions (default: ./tmp)")
    if !known { return nil,false }
    // Original outputProverLog is lazy, not demanded here. Following
    // raw executable descriptors and physical environment remain held.
    return v,true
}
