// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected Silver SilFrontend.scala b292849a and
// ViperFrontendAPI.scala 2e251736. Actual inherited source frontend
// state/phase/config owners; no native parser or actual verification.
package silver

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Delegate to the actual existing source superclass constructor. The
// actual source plugin reflection witness is mandatory; no empty
// initial plugin manager replacement.
func ScopedSourceInitSilFrontend(b *SilFrontendBase,self SilFrontend,reporter Reporter,w *ScopedSourcePluginReflection) bool {
    if b==nil || self==nil || b.Self()!=self || w==nil { return false }
    b.initSilFrontend(self,reporter,true,w)
    if b.fp_==nil || !b.fp_.sourceParserMode { return false }
    if _,known:=b.sourceStateFields(); !known { return false }
    _,known:=sourceInitialFrontendPlugins(b)
    return known
}

// Original ViperFrontendAPI trait constructor, after actual superclass:
// initialized=false, override val phases=Seq(ConsistencyCheck,Verification),
// then eager dummyInputFilename. Preserve same two actual phase objects.
func ScopedSourceInitViperFrontendAPI(self ViperFrontendAPI,b *SilFrontendBase,seqModule func()bool,varargs func([2]*Phase)bool)(sourcewriterlist.List[*Phase],bool) {
    unknown:=sourcewriterlist.List[*Phase]{}
    if b==nil || self==nil || b.Self()!=self || b.fp_==nil || !b.fp_.sourceParserMode { return unknown,false }
    if _,known:=b.sourceStateFields(); !known { return unknown,false }
    if _,marked,known:=b.DefaultPhasesBase.sourceFrontendPhases(); !marked || !known ||
        b.sourceAPIPhaseSelf!=nil { return unknown,false }
    self.setInitialized(false)
    if seqModule==nil || !seqModule() { return unknown,false }
    consistency:=self.ConsistencyCheck()
    verification:=self.Verification()
    if consistency!=b.consistencyCheckPhase || verification!=b.verificationPhase ||
        varargs==nil || !varargs([2]*Phase{consistency,verification}) { return unknown,false }
    phases:=sourcewriterlist.Literal(consistency,verification)
    b.sourceAPIPhaseOverride=phases
    b.sourceAPIPhaseSelf=self
    b.sourceAPIDummyInputFilename="dummy-file-to-prevent-cli-parser-from-complaining-about-missing-file-name.silver"
    return phases,true
}
func(b *SilFrontendBase) ScopedSourceAPIDummyInputFilename()(string,bool) {
    if b==nil || b.sourceAPIPhaseSelf==nil || b.Self()!=b.sourceAPIPhaseSelf || !b.sourceAPIPhaseOverride.Known() {
        return "",false
    }
    return b.sourceAPIDummyInputFilename,true
}

// Original initialize setVerifier(v), then _verifier=Some(v). Unlike
// DefaultFrontend.init, this does not change the frontend state.
func(b *SilFrontendBase) ScopedSourceAPISetVerifier(v Verifier) bool {
    if b==nil || v==nil || b.fp_==nil || !b.fp_.sourceParserMode || b.config_!=nil ||
        b.sourceAPIPhaseSelf==nil || b.Self()!=b.sourceAPIPhaseSelf { return false }
    owner,known:=b.sourceStateFields()
    if !known { return false }
    b.ver_=v
    owner.verifier=sourceoption.Some(v)
    b.verifier_=sourceFrontendNativeOption(owner.verifier)
    // Technical source callback belongs to the retained verifier identity.
    owner.verifyWitness=nil
    return true
}

// Original SilFrontend.parseCommandLine assigns _config only after
// configureVerifier returns. The same actual source base object must
// be returned by its actual verifier's retained config getter.
func(b *SilFrontendBase) ScopedSourceAPISetConfig(config *ScopedSourceSiliconFrontendBaseConfig) bool {
    if b==nil || b.fp_==nil || !b.fp_.sourceParserMode || b.config_!=nil ||
        b.sourceAPIPhaseSelf==nil || b.Self()!=b.sourceAPIPhaseSelf || !config.known() { return false }
    provider,ok:=b.ver_.(interface{ScopedSourceSilFrontendConfigValue()(*ScopedSourceSiliconFrontendBaseConfig,bool)})
    if !ok { return false }
    actual,known:=provider.ScopedSourceSilFrontendConfigValue()
    if !known || actual!=config { return false }
    b.sourceCLIConfig=config
    return true
}

// Called only at the source initialize method's final original
// assignment, after its actual resetPlugins source body returned.
func(b *SilFrontendBase) ScopedSourceAPISetInitialized(self ViperFrontendAPI) bool {
    if b==nil || self==nil || b.Self()!=self || b.sourceAPIPhaseSelf!=self ||
        b.fp_==nil || !b.fp_.sourceParserMode || b.sourceCLIConfig==nil { return false }
    if _,known:=b.sourceStateFields(); !known { return false }
    self.setInitialized(true)
    return true
}

func ScopedSourceAPICommandLine(args sourcewriterlist.List[string])(string,bool) {
    if !args.Known() { return "",false }
    return sourceFrontendCommandLine(args),true
}
