// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb and
// Silver 0fc31d20 SilFrontEndConfig.scala 8caa794d.
// Actual constructor composition through the final validation registration.
// The final verify() and inherited error dispatch are separate source
// boundaries; this retained graph is not a verified native Config.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

type sourceDirectSiliconConfigOwner struct {
    self *sourceDirectSiliconConfigOwner
    native *Config
    nativeBinding *sourceDirectConfigNativeBindingEffects
    base *silver.ScopedSourceSiliconFrontendBaseConfig
    final *sourceDirectSiliconConfigFinalOptions
    validations *sourceDirectConfigValidationRefs
    complete bool
    outputProverLog rt.Lazy[bool]
    outputProverLogKnown bool
    proverArgs rt.Lazy[sourceoption.Option[string]]
    exhaleMode,exhaleModeQP rt.Lazy[ExhaleMode]
    dependencyAnalysisOptions rt.Lazy[*DependencyAnalysisOptions]
    analyzeInfeasiblePaths rt.Lazy[bool]
    analyzeInfeasiblePathsKnown bool
    proverTimeout rt.Lazy[int32]
    proverTimeoutKnown bool
    z3Module,cvc5Module *sourceStdIOProverModuleWitness
    z3Exe,cvc5Exe rt.Lazy[string]
}

// In the qualified source-owner scope, the supplied module/Locale/Runtime
// witnesses are the actual retained source instances/providers, not new
// substitute classes. In particular no Locale startup is triggered here:
// the converter uses the existing owner only when its source value is
// demanded. The physical providers and native Config ABI remain unbound.
func newSourceDirectSiliconConfigOwner[F,P,U,R,L any](
    args sourcewriterlist.List[string],
    effects scallop.SourceScallopConcreteEffects,
    module func()(*scallop.SourceScallopPackageConverters[F,P,U,R],bool),
    convertCounterexample func(string)(silver.CounterexampleModel,bool),
    fileEffects silver.ScopedSourceConfigFileEffects[F],
    locale *sourceDirectDefaultLocaleOwner[L],
    z3,cvc5 *sourceStdIOProverModuleWitness,
    mapCompanion func()bool,
    join,state *sourceDirectConfigEnumWitness,
    runtime *sourceDirectConfigRuntimeWitness,
    siliconModule *sourceDirectSiliconModuleWitness,
    executorModule func()bool,
    api *sourceDirectZ3APIModuleWitness,
) (*sourceDirectSiliconConfigOwner,bool) {
    // Original single subclass object, allocated before the superclass
    // constructor. The native carrier retains only the actual source
    // representation; no ordinary parser or option object is initialized.
    owner:=&sourceDirectSiliconConfigOwner{}
    owner.self=owner
    native:=&Config{sourceDirect:owner}
    owner.native=native
    base,known:=silver.NewScopedSourceSiliconFrontendBaseConfig(args,effects,module,convertCounterexample,fileEffects)
    if !known { return nil,false }
    root,known:=base.ScopedSiliconSourceRoot()
    if !known { return nil,false }
    converters,known:=newSourceDirectSiliconConfigConverterPrefix()
    if !known { return nil,false }
    prefix,known:=newSourceDirectSiliconConfigOptionPrefix(root,converters)
    if !known { return nil,false }
    logProps,known:=newSourceDirectSiliconConfigLogPropsOptions(prefix,locale)
    if !known { return nil,false }
    timeout,known:=newSourceDirectSiliconConfigTimeoutOptions(logProps)
    if !known { return nil,false }
    executable,known:=newSourceDirectSiliconConfigExecutableOptions(timeout,z3,cvc5)
    if !known { return nil,false }
    prover,known:=newSourceDirectSiliconConfigProverOptions(executable,mapCompanion)
    if !known { return nil,false }
    enums,known:=newSourceDirectSiliconConfigEnumOptions(prover,join,state)
    if !known { return nil,false }
    parallel,known:=newSourceDirectSiliconConfigParallelOptions(enums,runtime)
    if !known { return nil,false }
    reporting,known:=newSourceDirectSiliconConfigReportingOptions(parallel,siliconModule,executorModule)
    if !known { return nil,false }
    final,known:=newSourceDirectSiliconConfigFinalOptions(reporting,z3,cvc5,api)
    if !known { return nil,false }
    refs,known:=newSourceDirectConfigValidationRefs(base,final)
    if !known { return nil,false }
    if !registerSourceDirectConfigValidationPrefix(refs,z3,cvc5,api) { return nil,false }
    if !sourceDirectConfigRegisterMaskValidations(refs,state) { return nil,false }
    if !registerSourceDirectConfigFinalValidations(refs,locale,z3) { return nil,false }
    owner.base=base
    owner.final=final
    owner.validations=refs
    owner.z3Module=z3
    owner.cvc5Module=cvc5
    native.defaultProverSaturationTimeoutWeights=timeout.defaultProverSaturationTimeoutWeights
    return owner,true
}
