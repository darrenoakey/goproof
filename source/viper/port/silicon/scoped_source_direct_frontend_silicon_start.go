// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silicon.scala f6a8ac73 54203049 start().
// Direct selected DefaultMainVerifier constructor/lifecycle dependency
// from the independently retained integrator source cohort c2cff58:
// construct 3ffb0ab9, worker 27b718a0, pool 62993289, life 5e24281c.
// These exact dependencies must be composed at integration. Positive
// DependencyAnalysisAwareMainVerifier source constructor is still held.
// No actual logging, verifier startup, worker/pool or solver invocation.
package silicon

type sourceDirectSiliconStartEffects[L,G any] struct {
    logLevels sourceDirectSiliconLogLevelEffects[L,G]
    mainNew *sourceMainVerifierNewEffects
    worker func(*DefaultMainVerifierImpl)(*sourceMainWorkerWitness,bool)
    pool func(*DefaultMainVerifierImpl)(*sourceVerificationPoolNewEffects,bool)
    lifecycle func(*DefaultMainVerifierImpl)(*sourceMainLifecycleWitness,bool)
}

// Original Silicon.start: assert Configured, assign Started, set
// log levels, choose actual class from config and assign verifier,
// then independently demand verifier.start(). The selected default
// class route uses the same genuine Main source constructor and actual
// lazy worker/pool/lifecycle owners; no ordinary verifier substitution.
func sourceDirectSiliconStart[L,G any](x *Silicon,w sourceDirectSiliconStartEffects[L,G]) bool {
    owner,known:=sourceDirectSiliconOwner(x)
    if !known { return false }
    state:=x.lifetimeState
    configured,known:=owner.sourceLifetimeValue("Configured")
    if !known || state!=configured { return false } // actual assertion held
    started,known:=owner.sourceLifetimeValue("Started")
    if !known { return false }
    x.lifetimeState=started

    if !sourceDirectSiliconSetLogLevelsFromConfig(x,w.logLevels) { return false }
    // Original independent config getter followed by the actual lazy
    // isDependencyAnalysisEnabled field.
    config:=x.Config()
    if _,known:=sourceDirectNativeConfigOwner(config); !known { return false }
    dependency,known:=sourceConfigDependencyEnabled(config,config.sourceDependency)
    if !known { return false }
    if dependency {
        // Original new DependencyAnalysisAwareMainVerifier branch.
        // Its actual source constructor is not yet translated. Never
        // fall through to the default class or an ordinary verifier.
        return false
    }

    // Original new class demand precedes config, reporter, symbExLog
    // argument evaluation. Use the actual retained integrator constructor.
    token,known:=sourceMainVerifierNewDemand(w.mainNew)
    if !known { return false }
    config=x.Config()
    reporter:=x.reporter
    log:=x.SymbExLog()
    main,known:=sourceMainVerifierConstruct(token,config,reporter,log)
    if !known { return false }
    x.verifier=main

    // Technical source witness attachment only; no lazy component
    // creation/callback startup occurs before the original start demand.
    if w.worker==nil { return false }
    worker,known:=w.worker(main)
    if !known || !sourceMainBindWorker(main,worker) { return false }
    if w.pool==nil { return false }
    pool,known:=w.pool(main)
    if !known || !sourceMainBindVerificationPool(main,pool) { return false }
    if w.lifecycle==nil { return false }
    life,known:=w.lifecycle(main)
    if !known || !sourceMainBindLifecycle(main,life) { return false }

    // Original independent verifier getter and actual Main.start.
    actual,ok:=x.verifier.(*DefaultMainVerifierImpl)
    if !ok || actual!=main { return false }
    return sourceMainVerifierLifecycle(&actual.DefaultMainVerifierBase,"Start")
}
