// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silicon.scala f6a8ac73 54203049 verify/reset
// lifetime prefix on the actual per-instance source nested module.
// Existing integrator scoped_source_verify_prefix.go54414e6e at
// c3488f81 direct-owner extension. No solver/runtime invocation.
package silicon

// Original reset: assert independent Started || Running comparisons,
// then zero times, then actual verifier.reset. Actual assertion
// throwable remains held for an invalid source owner/state.
func sourceDirectSiliconReset(x *Silicon,resetVerifier func(DefaultMainVerifier)bool) bool {
    owner,known:=sourceDirectSiliconOwner(x)
    if !known { return false }
    state:=x.lifetimeState
    started,known:=owner.sourceLifetimeValue("Started")
    if !known { return false }
    if state!=started {
        state=x.lifetimeState
        running,known:=owner.sourceLifetimeValue("Running")
        if !known || state!=running { return false }
    }
    x.startTime=0
    x.elapsedMillis=0
    if resetVerifier==nil { return false }
    return resetVerifier(x.verifier)
}

// Original match uses four stable module patterns in source order.
// The invalid state sys.error occurrences remain held. On Running,
// demand original reset assertion and body; finally independently
// demand Running and assign the same actual per-instance object.
func sourceDirectSiliconVerifyEnter(x *Silicon,resetVerifier func(DefaultMainVerifier)bool) bool {
    owner,known:=sourceDirectSiliconOwner(x)
    if !known { return false }
    state:=x.lifetimeState
    instantiated,known:=owner.sourceLifetimeValue("Instantiated")
    if !known || state==instantiated { return false }
    configured,known:=owner.sourceLifetimeValue("Configured")
    if !known || state==configured { return false }
    started,known:=owner.sourceLifetimeValue("Started")
    if !known { return false }
    if state!=started {
        running,known:=owner.sourceLifetimeValue("Running")
        if !known || state!=running { return false }
        if !sourceDirectSiliconReset(x,resetVerifier) { return false }
    }
    running,known:=owner.sourceLifetimeValue("Running")
    if !known { return false }
    x.lifetimeState=running
    return true
}

// Original independent Silicon.dummyInputFilename actual companion
// demand after config.file(), not the ordinary native module.
func sourceDirectSiliconVerifyDummyFilename(x *Silicon)(string,bool) {
    owner,known:=sourceDirectSiliconOwner(x)
    if !known { return "",false }
    module,known:=sourceDirectSiliconModuleAccess(owner.module)
    if !known { return "",false }
    return module.dummyInputFilename,true
}
