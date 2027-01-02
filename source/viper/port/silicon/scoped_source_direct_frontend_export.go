// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Selected original Gobra backend direct source handoff to actual
// SiliconFrontendAPI constructor/initialize/verify/stop. The opaque
// binding can only be created from actual retained selected source
// owners in silicon, never from an ordinary native API constructor.
// Physical providers and actual invocation remain unbound.
package silicon

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

type ScopedSourceSiliconFrontendThrowable = sourceDirectScallopThrowable

type ScopedSourceSiliconFrontendBinding struct {
    self *ScopedSourceSiliconFrontendBinding
    class func()bool
    construct func(silver.Reporter)(*SiliconFrontendAPI,bool)
    executor func(*Silicon)(*sourceSiliconExecutorEffects,bool)
}
func newScopedSourceSiliconFrontendBinding[L,G any](class func()bool,construction sourceDirectSiliconFrontendConstructionEffects,start sourceDirectSiliconStartEffects[L,G],
    executor func(*Silicon)(*sourceSiliconExecutorEffects,bool))(*ScopedSourceSiliconFrontendBinding,bool) {
    if class==nil || executor==nil { return nil,false }
    w:=&ScopedSourceSiliconFrontendBinding{class:class,executor:executor}
    w.self=w
    w.construct=func(reporter silver.Reporter)(*SiliconFrontendAPI,bool){
        return newSourceDirectSiliconFrontendAPI(reporter,construction,start)
    }
    return w,true
}
func(w *ScopedSourceSiliconFrontendBinding) known()bool {
    return w!=nil && w.self==w && w.class!=nil && w.construct!=nil && w.executor!=nil
}

// Original new class occurrence before constructor argument evaluation.
// One constructor demand token, tied to the actual source binding.
type ScopedSourceSiliconFrontendNewToken struct {
    self *ScopedSourceSiliconFrontendNewToken
    binding *ScopedSourceSiliconFrontendBinding
    used bool
}
func ScopedSourceSiliconFrontendNewDemand(w *ScopedSourceSiliconFrontendBinding)(*ScopedSourceSiliconFrontendNewToken,bool) {
    if !w.known() || !w.class() { return nil,false }
    token:=&ScopedSourceSiliconFrontendNewToken{binding:w}
    token.self=token
    return token,true
}
func ScopedSourceSiliconFrontendConstruct(t *ScopedSourceSiliconFrontendNewToken,reporter silver.Reporter)(*SiliconFrontendAPI,bool) {
    if t==nil || t.self!=t || t.used || !t.binding.known() { return nil,false }
    t.used=true
    api,known:=t.binding.construct(reporter)
    if !known || api==nil { return nil,false }
    owner,known:=sourceDirectSiliconFrontendOwnerValue(&api.SiliconFrontendBase)
    if !known || owner.bridge!=nil { return nil,false }
    owner.bridge=t.binding
    return api,true
}
func scopedSourceSiliconFrontendOwner(api *SiliconFrontendAPI)(*sourceDirectSiliconFrontendOwner,bool) {
    if api==nil { return nil,false }
    owner,known:=sourceDirectSiliconFrontendOwnerValue(&api.SiliconFrontendBase)
    if !known || !owner.bridge.known() { return nil,false }
    return owner,true
}
func ScopedSourceSiliconFrontendInitialize(api *SiliconFrontendAPI,args sourcewriterlist.List[string])(sourceoption.Option[ScopedSourceSiliconFrontendThrowable],bool) {
    if _,known:=scopedSourceSiliconFrontendOwner(api); !known { return sourceoption.Option[ScopedSourceSiliconFrontendThrowable]{},false }
    return sourceDirectSiliconFrontendInitialize(api,args)
}
func ScopedSourceSiliconFrontendVerify(api *SiliconFrontendAPI,program *silver.Program)(silver.VerificationResult,bool) {
    owner,known:=scopedSourceSiliconFrontendOwner(api)
    if !known { return nil,false }
    initialized,known:=api.SilFrontendBase.ScopedSourceAPIInitialized(api)
    if !known || !initialized { return nil,false }
    executor:=owner.verifyExecutor
    if executor==nil {
        executor,known=owner.bridge.executor(api.siliconInstance)
        if !known { return nil,false }
    }
    return sourceDirectSiliconFrontendVerify(api,program,executor)
}
func ScopedSourceSiliconFrontendStop(api *SiliconFrontendAPI)bool {
    if _,known:=scopedSourceSiliconFrontendOwner(api); !known { return false }
    return sourceDirectSiliconFrontendStop(api)
}

// Original siliconApi.verifier getter, retaining the actual verifier
// selected by the same initialized source frontend. No native observer.
func ScopedSourceSiliconFrontendVerifier(api *SiliconFrontendAPI)(silver.Verifier,bool) {
    if _,known:=scopedSourceSiliconFrontendOwner(api); !known { return nil,false }
    verifier,ok:=api.Verifier().(*Silicon)
    if !ok || verifier!=api.siliconInstance { return nil,false }
    if _,known:=sourceDirectSiliconOwner(verifier); !known { return nil,false }
    return verifier,true
}
