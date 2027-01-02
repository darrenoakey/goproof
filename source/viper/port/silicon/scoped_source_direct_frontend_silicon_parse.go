// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silicon.scala f6a8ac73 54203049 parseCommandLine.
// Actual source constructor, retained Config identity and SymbExLogger
// source body; no ordinary parser or actual logger/file/solver invocation.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

type sourceDirectConfigConstructor struct {
    self *sourceDirectConfigConstructor
    construct func(sourcewriterlist.List[string])(*sourceDirectSiliconConfigOwner,sourceoption.Option[sourceDirectScallopThrowable],bool)
    binding *sourceDirectConfigNativeBindingEffects
}

// Retain the actual generic original Config constructor specialization.
// No arbitrary native constructor callback or prebuilt Config value.
// Every demand creates the original new source Config with these exact
// retained dependency owners, including final verify/onError.
func newSourceDirectConfigConstructor[F,P,U,R,L any](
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
    verifyEffects sourceDirectSiliconConfigVerifyEffects,
    binding *sourceDirectConfigNativeBindingEffects,
)(*sourceDirectConfigConstructor,bool) {
    if binding==nil || binding.self!=binding { return nil,false }
    ctor:=&sourceDirectConfigConstructor{binding:binding}
    ctor.self=ctor
    ctor.construct=func(args sourcewriterlist.List[string])(*sourceDirectSiliconConfigOwner,sourceoption.Option[sourceDirectScallopThrowable],bool){
        return newSourceDirectSiliconConfig(args,effects,module,convertCounterexample,fileEffects,locale,
            z3,cvc5,mapCompanion,join,state,runtime,siliconModule,executorModule,api,verifyEffects)
    }
    return ctor,true
}

// Original parseCommandLine:
// assert Instantiated; state=Configured; _config=new Config(args);
// if (!config.exit) _symbExLog=SymbExLogger.ofConfig(_config,reporter).
// A known Some is the exact typed Config constructor throwable; an
// unqualified assertion/provider exception remains unknown.
func sourceDirectSiliconParseCommandLine(x *Silicon,args sourcewriterlist.List[string],ctor *sourceDirectConfigConstructor,logger *sourceDirectSymbExLoggerEffects)(sourceoption.Option[sourceDirectScallopThrowable],bool) {
    unknown:=sourceoption.Option[sourceDirectScallopThrowable]{}
    owner,known:=sourceDirectSiliconOwner(x)
    if !known || !args.Known() { return unknown,false }
    // Original actual receiver field evaluated before the singleton
    // reference and equality, then independent Configured demand.
    state:=x.lifetimeState
    instantiated,known:=owner.sourceLifetimeValue("Instantiated")
    if !known || state!=instantiated { return unknown,false }
    configured,known:=owner.sourceLifetimeValue("Configured")
    if !known { return unknown,false }
    x.lifetimeState=configured

    if ctor==nil || ctor.self!=ctor || ctor.construct==nil { return unknown,false }
    configOwner,thrown,known:=ctor.construct(args)
    if !known || !thrown.Known() { return unknown,false }
    if thrown.IsDefined() { return thrown,true }
    if !configOwner.sourceComplete() { return unknown,false }
    retainedArgs,known:=configOwner.base.ScopedSiliconSourceArguments()
    if !known { return unknown,false }
    same,known:=sourcewriterlist.Same(args,retainedArgs)
    if !known || !same { return unknown,false }
    config,known:=sourceDirectNativeConfigValue(configOwner,ctor.binding)
    if !known { return unknown,false }
    x.config_=config

    // Original independent config getter, then source exit def.
    current,known:=sourceDirectNativeConfigOwner(x.Config())
    if !known { return unknown,false }
    exit,known:=current.sourceExit()
    if !known { return unknown,false }
    if !exit {
        // Actual SymbExLogger module receiver before argument field reads.
        if logger==nil || logger.module==nil || !logger.module() { return unknown,false }
        configuredLogger,known:=sourceDirectSymbExLoggerOfConfig(x.config_,x.reporter,logger)
        if !known || configuredLogger==nil { return unknown,false }
        x.symbExLog_=configuredLogger
    }
    return sourceoption.None[sourceDirectScallopThrowable](),true
}
