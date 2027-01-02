// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silicon.scala f6a8ac73 54203049 SiliconFrontend/
// SiliconFrontendAPI and Silver ViperFrontendAPI.scala 2e251736.
// Actual selected constructor/CreateVerifier/configureVerifier/initialize
// source composition. No ordinary parser/backend or actual runtime.
package silicon

import (
    "unicode/utf8"

    "gobra-direct/viper/deps/logging"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

// Original Seq("args" -> fullCmd): Scala2.13.18 Predef26dbc568
// ArrowAssoc, Tuple2 3429ed7d, package f84dcfd8 immutable Seq alias,
// immutable Seq81a40c1c delegates to List. Actual source tuple owner
// retains the key and Any payload; no native tuple slice projection.
type sourceDirectSiliconDebugTuple struct {
    self *sourceDirectSiliconDebugTuple
    first string
    second any
}
type sourceDirectSiliconFrontendCreateEffects struct {
    siliconClass func()bool
    seqModule func()bool
    arrowAssoc func()bool
    tuple2Class func()bool
    varargs func(*sourceDirectSiliconDebugTuple)bool
    silicon sourceDirectSiliconConstructorEffects
}

type sourceDirectSiliconFrontendConstructionEffects struct {
    // Original ViperStdOutLogger("SiliconFrontend","INFO").get
    // actual source default argument, not a native logger.
    defaultLogger func()(*logging.Logger,bool)
    reflection *silver.ScopedSourcePluginReflection
    phaseSeqModule func()bool
    phaseVarargs func([2]*silver.Phase)bool
    create sourceDirectSiliconFrontendCreateEffects
    config *sourceDirectConfigConstructor
    symbEx *sourceDirectSymbExLoggerEffects
    closeSymbExLog func(SymbExLogger[MemberSymbExLogger])bool
    resetPlugins silver.ScopedSourceAPIResetPluginEffects
}
type sourceDirectSiliconFrontendOwner struct {
    self *sourceDirectSiliconFrontendOwner
    native *SiliconFrontendAPI
    phases sourcewriterlist.List[*silver.Phase]
    effects sourceDirectSiliconFrontendConstructionEffects
    start func(*Silicon)bool
    verifyExecutor *sourceSiliconExecutorEffects
    bridge *ScopedSourceSiliconFrontendBinding
    complete bool
}

// Original actual frontend object: default logger argument before
// inherited source SilFrontend constructor, then ViperFrontendAPI
// trait initialization on the same source object.
func newSourceDirectSiliconFrontendAPI[L,G any](reporter silver.Reporter,w sourceDirectSiliconFrontendConstructionEffects,start sourceDirectSiliconStartEffects[L,G])(*SiliconFrontendAPI,bool) {
    if w.reflection==nil || w.resetPlugins.Reflection!=w.reflection { return nil,false }
    owner:=&sourceDirectSiliconFrontendOwner{effects:w}
    owner.self=owner
    x:=&SiliconFrontendAPI{}
    x.SiliconFrontendBase.sourceDirect=owner
    owner.native=x
    owner.start=func(verifier *Silicon)bool{return sourceDirectSiliconStart(verifier,start)}
    x.InitSelf(x)
    if w.defaultLogger==nil { return nil,false }
    logger,known:=w.defaultLogger()
    if !known || logger==nil { return nil,false }
    x.siliconLogger=func()*logging.Logger{return logger}
    if !silver.ScopedSourceInitSilFrontend(&x.SilFrontendBase,x,reporter,w.reflection) { return nil,false }
    x.siliconInstance=nil
    phases,known:=silver.ScopedSourceInitViperFrontendAPI(x,&x.SilFrontendBase,w.phaseSeqModule,w.phaseVarargs)
    if !known { return nil,false }
    owner.phases=phases
    // Compatibility pointer view only; actual source phase List remains
    // retained by the original Silver source API phase owner.
    x.apiPhases=phases.Values()
    owner.complete=true
    return x,true
}

func sourceDirectSiliconFrontendOwnerValue(b *SiliconFrontendBase)(*sourceDirectSiliconFrontendOwner,bool) {
    if b==nil || b.sourceDirect==nil { return nil,false }
    owner:=b.sourceDirect
    if owner.self!=owner || owner.native==nil || &owner.native.SiliconFrontendBase!=b ||
        !owner.complete || !owner.phases.Known() || owner.phases.Len()!=2 || owner.start==nil ||
        owner.native.scopedTerminal!=nil { return nil,false }
    return owner,true
}
func(b *SiliconFrontendBase) requireOrdinarySiliconFrontendProjection() {
    if b!=nil && b.sourceDirect!=nil {
        panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SiliconFrontend ordinary route held"})
    }
}

// Original createVerifier(fullCmd): new Silicon class demand before
// reporter and Seq("args" -> fullCmd), then assign and return actual
// verifier instance. The debug tuple/list is the actual source owner.
func sourceDirectSiliconFrontendCreateVerifier(b *SiliconFrontendBase,fullCmd string)(*Silicon,bool) {
    owner,known:=sourceDirectSiliconFrontendOwnerValue(b)
    if !known { return nil,false }
    w:=owner.effects.create
    if w.siliconClass==nil || !w.siliconClass() { return nil,false }
    reporter:=b.Reporter()
    if w.seqModule==nil || !w.seqModule() { return nil,false }
    if w.arrowAssoc==nil || !w.arrowAssoc() || !utf8.ValidString(fullCmd) { return nil,false }
    if w.tuple2Class==nil || !w.tuple2Class() { return nil,false }
    tuple:=&sourceDirectSiliconDebugTuple{first:"args",second:fullCmd}
    tuple.self=tuple
    if w.varargs==nil || !w.varargs(tuple) { return nil,false }
    debug:=sourcewriterlist.Literal(tuple)
    verifier,known:=newSourceDirectSilicon(reporter,debug,func(value sourcewriterlist.List[*sourceDirectSiliconDebugTuple])bool{
        same,known:=sourcewriterlist.Same(value,debug)
        return known && same && value.Len()==1 && sourcewriterlist.Head(value)==tuple && tuple.self==tuple
    },w.silicon)
    if !known { return nil,false }
    b.siliconInstance=verifier
    // Technical verification witness is specific to the new verifier.
    owner.verifyExecutor=nil
    return b.siliconInstance,true
}

// The actual source verifier exposes its retained original source
// superclass config view for Silver. Original null before configure.
func(x *Silicon) ScopedSourceSilFrontendConfigValue()(*silver.ScopedSourceSiliconFrontendBaseConfig,bool) {
    if _,known:=sourceDirectSiliconOwner(x); !known { return nil,false }
    config:=x.Config()
    if config==nil { return nil,true }
    owner,known:=sourceDirectNativeConfigOwner(config)
    if !known { return nil,false }
    return owner.base,true
}

func sourceDirectSiliconFrontendConfigureVerifier(b *SiliconFrontendBase,args sourcewriterlist.List[string])(*Config,sourceoption.Option[sourceDirectScallopThrowable],bool) {
    unknown:=sourceoption.Option[sourceDirectScallopThrowable]{}
    owner,known:=sourceDirectSiliconFrontendOwnerValue(b)
    if !known { return nil,unknown,false }
    thrown,known:=sourceDirectSiliconParseCommandLine(b.siliconInstance,args,owner.effects.config,owner.effects.symbEx)
    if !known || !thrown.Known() { return nil,unknown,false }
    if thrown.IsDefined() { return nil,thrown,true }
    // Original independent siliconInstance.config.error.isEmpty,
    // then conditional independent config.exit and start demand.
    config,known:=sourceDirectNativeConfigOwner(b.siliconInstance.Config())
    if !known { return nil,unknown,false }
    errors,known:=config.sourceError()
    if !known { return nil,unknown,false }
    if errors.IsEmpty() {
        config,known=sourceDirectNativeConfigOwner(b.siliconInstance.Config())
        if !known { return nil,unknown,false }
        exit,known:=config.sourceExit()
        if !known { return nil,unknown,false }
        if !exit {
            if !owner.start(b.siliconInstance) { return nil,unknown,false }
        }
    }
    actual:=b.siliconInstance.Config()
    if _,known:=sourceDirectNativeConfigOwner(actual); !known { return nil,unknown,false }
    return actual,sourceoption.None[sourceDirectScallopThrowable](),true
}

func sourceDirectSiliconFrontendAttachDependencyAnalysisInfo(b *SiliconFrontendBase)(bool,bool) {
    if _,known:=sourceDirectSiliconFrontendOwnerValue(b); !known { return false,false }
    if b.siliconInstance==nil { return false,true }
    config:=b.siliconInstance.Config()
    if config==nil { return false,true }
    config=b.siliconInstance.Config()
    if _,known:=sourceDirectNativeConfigOwner(config); !known { return false,false }
    return sourceConfigDependencyEnabled(config,config.sourceDependency)
}
func sourceDirectSiliconFrontendBackendTypeFormat(b *SiliconFrontendBase)(sourceoption.Option[string],bool) {
    if _,known:=sourceDirectSiliconFrontendOwnerValue(b); !known { return sourceoption.Option[string]{},false }
    return sourceoption.Some("SMTLIB"),true
}

// Original ViperFrontendAPI.initialize(args): create original verifier
// from mkString, _ver then actual Some(_verifier), two argument appends,
// configureVerifier and source _config, resetPlugins, initialized=true.
// This source route is separate from ordinary observed native Initialize.
func sourceDirectSiliconFrontendInitialize(x *SiliconFrontendAPI,args sourcewriterlist.List[string])(sourceoption.Option[sourceDirectScallopThrowable],bool) {
    unknown:=sourceoption.Option[sourceDirectScallopThrowable]{}
    if x==nil || !args.Known() { return unknown,false }
    owner,known:=sourceDirectSiliconFrontendOwnerValue(&x.SiliconFrontendBase)
    if !known { return unknown,false }
    fullCmd,known:=silver.ScopedSourceAPICommandLine(args)
    if !known { return unknown,false }
    verifier,known:=sourceDirectSiliconFrontendCreateVerifier(&x.SiliconFrontendBase,fullCmd)
    if !known || !x.SilFrontendBase.ScopedSourceAPISetVerifier(verifier) { return unknown,false }
    forwarded:=sourcewriterlist.AppendOne(args,"--ignoreFile")
    dummy,known:=x.SilFrontendBase.ScopedSourceAPIDummyInputFilename()
    if !known { return unknown,false }
    forwarded=sourcewriterlist.AppendOne(forwarded,dummy)
    nativeConfig,thrown,known:=sourceDirectSiliconFrontendConfigureVerifier(&x.SiliconFrontendBase,forwarded)
    if !known || !thrown.Known() { return unknown,false }
    if thrown.IsDefined() { return thrown,true }
    config,known:=sourceDirectNativeConfigOwner(nativeConfig)
    if !known || !x.SilFrontendBase.ScopedSourceAPISetConfig(config.base) { return unknown,false }
    if !x.SilFrontendBase.ScopedSourceAPIResetPlugins(x,owner.effects.resetPlugins) { return unknown,false }
    if !x.SilFrontendBase.ScopedSourceAPISetInitialized(x) { return unknown,false }
    return sourceoption.None[sourceDirectScallopThrowable](),true
}
