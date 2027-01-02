// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silicon.scala f6a8ac73 54203049, actual class
// constructor and per-instance LifetimeState nested module ownership.
// Physical trait/module/class witnesses remain explicit. No ordinary
// native parser, logger, verifier or solver invocation.
package silicon

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

// The nested module is an instance member of the original Silicon
// object. Its four ordinary singleton objects are distinct per-instance source owners,
// not the ordinary package-global native state values.
type sourceDirectSiliconLifetimeEffects struct {
    module func(*Silicon)(first,known bool)
    state func(*Silicon,string)(first,known bool)
}
type sourceDirectSiliconLifetimeOwner struct {
    self *sourceDirectSiliconLifetimeOwner
    silicon *sourceDirectSiliconVerifierOwner
    instantiated,configured,started,running LifetimeState
}
type sourceDirectSiliconInstantiated struct { owner *sourceDirectSiliconLifetimeOwner }
type sourceDirectSiliconConfigured struct { owner *sourceDirectSiliconLifetimeOwner }
type sourceDirectSiliconStarted struct { owner *sourceDirectSiliconLifetimeOwner }
type sourceDirectSiliconRunning struct { owner *sourceDirectSiliconLifetimeOwner }
func(*sourceDirectSiliconInstantiated) Is_LifetimeState(){}
func(*sourceDirectSiliconConfigured) Is_LifetimeState(){}
func(*sourceDirectSiliconStarted) Is_LifetimeState(){}
func(*sourceDirectSiliconRunning) Is_LifetimeState(){}

type sourceDirectSiliconVerifierOwner struct {
    self *sourceDirectSiliconVerifierOwner
    native *Silicon
    module *sourceDirectSiliconModuleWitness
    lifetimeEffects *sourceDirectSiliconLifetimeEffects
    lifetime *sourceDirectSiliconLifetimeOwner
    debugInfo any // actual retained original source Seq owner, no native projection
    dependencies sourcewriterlist.List[*silver.DefaultDependency]
    complete bool
}

func(o *sourceDirectSiliconVerifierOwner) sourceLifetimeValue(name string)(LifetimeState,bool) {
    if o==nil || o.self!=o || o.native==nil || o.native.sourceDirect!=o ||
        o.lifetimeEffects==nil || o.lifetimeEffects.module==nil || o.lifetimeEffects.state==nil {
        return nil,false
    }
    first,known:=o.lifetimeEffects.module(o.native)
    if !known { return nil,false }
    if first {
        if o.lifetime!=nil { return nil,false }
        module:=&sourceDirectSiliconLifetimeOwner{silicon:o}
        module.self=module
        o.lifetime=module
    }
    m:=o.lifetime
    if m==nil || m.self!=m || m.silicon!=o { return nil,false }
    var field *LifetimeState
    switch name {
    case "Instantiated": field=&m.instantiated
    case "Configured": field=&m.configured
    case "Started": field=&m.started
    case "Running": field=&m.running
    default: return nil,false
    }
    first,known=o.lifetimeEffects.state(o.native,name)
    if !known { return nil,false }
    if first {
        if *field!=nil { return nil,false }
        switch name {
        case "Instantiated": *field=&sourceDirectSiliconInstantiated{owner:m}
        case "Configured": *field=&sourceDirectSiliconConfigured{owner:m}
        case "Started": *field=&sourceDirectSiliconStarted{owner:m}
        case "Running": *field=&sourceDirectSiliconRunning{owner:m}
        }
    }
    return *field,*field!=nil
}

type sourceDirectSiliconConstructorEffects struct {
    module *sourceDirectSiliconModuleWitness
    lifetime *sourceDirectSiliconLifetimeEffects
    reporterKnown func(silver.Reporter)bool
    initActualTraits func(*Silicon)bool
}

// Original primary constructor on one concrete *Silicon identity.
// D is the actual existing selected Seq[(String,Any)] representation;
// caller must supply it and its genuine owner admission witness. No
// conversion to a native slice or interpretation of opaque debug values.
func newSourceDirectSilicon[D any](reporter silver.Reporter,debugInfo D,debugInfoKnown func(D)bool,w sourceDirectSiliconConstructorEffects)(*Silicon,bool) {
    if w.reporterKnown==nil || !w.reporterKnown(reporter) || debugInfoKnown==nil || !debugInfoKnown(debugInfo) ||
        w.initActualTraits==nil { return nil,false }
    owner:=&sourceDirectSiliconVerifierOwner{module:w.module,lifetimeEffects:w.lifetime,debugInfo:debugInfo}
    owner.self=owner
    x:=&Silicon{reporter:reporter,sourceDirect:owner}
    owner.native=x
    // Original inherited Verifier/LifetimeComponent/LazyLogging
    // initialization precedes the subclass eagerly initialized vals.
    if !w.initActualTraits(x) { return nil,false }
    m,known:=sourceDirectSiliconModuleAccess(w.module)
    if !known { return nil,false }
    x.name=m.name
    m,known=sourceDirectSiliconModuleAccess(w.module)
    if !known { return nil,false }
    x.version=m.version
    m,known=sourceDirectSiliconModuleAccess(w.module)
    if !known { return nil,false }
    x.buildVersion="<unknown-build-version>"
    if m.buildVersion.IsDefined() { x.buildVersion=m.buildVersion.Get() }
    m,known=sourceDirectSiliconModuleAccess(w.module)
    if !known { return nil,false }
    x.copyright=m.copyright
    m,known=sourceDirectSiliconModuleAccess(w.module)
    if !known { return nil,false }
    owner.dependencies=m.dependencies
    // Original null config/symbExLog fields before the nested lifetime
    // module's Instantiated demand; verifier and times retain zero state.
    x.config_=nil
    x.symbExLog_=nil
    initial,known:=owner.sourceLifetimeValue("Instantiated")
    if !known { return nil,false }
    x.lifetimeState=initial
    x.verifier=nil
    x.startTime=0
    x.elapsedMillis=0
    owner.complete=true
    return x,true
}

func sourceDirectSiliconOwner(x *Silicon)(*sourceDirectSiliconVerifierOwner,bool) {
    if x==nil || x.sourceDirect==nil { return nil,false }
    o:=x.sourceDirect
    if o.self!=o || o.native!=x || !o.complete || o.lifetime==nil ||
        o.lifetime.self!=o.lifetime || o.lifetime.silicon!=o || x.lifetimeState==nil ||
        !utf8.ValidString(x.name) || !utf8.ValidString(x.version) || !utf8.ValidString(x.buildVersion) ||
        !o.dependencies.Known() { return nil,false }
    m:=o.lifetime
    if x.lifetimeState!=m.instantiated && x.lifetimeState!=m.configured &&
        x.lifetimeState!=m.started && x.lifetimeState!=m.running { return nil,false }
    return o,true
}
func sourceDirectSiliconDependencies(x *Silicon)(sourcewriterlist.List[*silver.DefaultDependency],bool) {
    owner,known:=sourceDirectSiliconOwner(x)
    if !known { return sourcewriterlist.List[*silver.DefaultDependency]{},false }
    return owner.dependencies,true
}
func(x *Silicon) requireOrdinarySiliconProjection() {
    if x!=nil && x.sourceDirect!=nil {
        panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Silicon ordinary lifecycle/projection held"})
    }
}
