// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected ViperFrontendAPI.scala 2e251736 verify and stop.
// Actual retained source state, two-phase driver and backend callback;
// no native verifier/result substitution or actual runtime.
package silver

import "gobra-direct/viper/deps/sourceoption"

func(b *SilFrontendBase) ScopedSourceAPIBindVerification(self ViperFrontendAPI,verifier Verifier,invoke func(Verifier,*Program)(VerificationResult,bool)) bool {
    if b==nil || self==nil || b.Self()!=self || b.sourceAPIPhaseSelf!=self ||
        b.fp_==nil || !b.fp_.sourceParserMode || b.ver_!=verifier { return false }
    return sourceBindFrontendVerify(&b.DefaultFrontendBase,&sourceFrontendVerifyWitness{verifier:verifier,invoke:invoke})
}

func(b *SilFrontendBase) ScopedSourceAPIInitialized(self ViperFrontendAPI)(bool,bool) {
    if b==nil || self==nil || b.Self()!=self || b.sourceAPIPhaseSelf!=self ||
        b.fp_==nil || !b.fp_.sourceParserMode { return false,false }
    return self.initialized(),true
}

// Original verify checks initialized, sets starting state, assigns
// actual Some(program), runs retained source phases and returns result.
// The actual IllegalStateException on an uninitialized receiver is
// not synthesized in this represented source return channel.
func(b *SilFrontendBase) ScopedSourceAPIVerify(self ViperFrontendAPI,program *Program)(VerificationResult,bool) {
    if b==nil || self==nil || b.Self()!=self || b.sourceAPIPhaseSelf!=self ||
        b.fp_==nil || !b.fp_.sourceParserMode || !self.initialized() { return nil,false }
    owner,known:=b.sourceStateFields()
    if !known || owner.verifyWitness==nil || !owner.verifier.IsDefined() ||
        owner.verifyWitness.verifier!=owner.verifier.Get() { return nil,false }
    if _,known:=ScopedSourceProgramFieldsOf(program); !known { return nil,false }
    // Original ViperFrontendAPI.setStartingState: _state=ConsistencyCheck.
    b.state_=DefaultStates.ConsistencyCheck()
    owner.program=sourceoption.Some(program)
    b.program_=sourceFrontendNativeOption(owner.program)
    self.RunAllPhases()
    result:=self.Result()
    return result,sourceFrontendVerificationResultKnown(result)
}

// Original stop checks initialized and foreach on the retained
// actual _verifier Option. None does not call the backend.
func(b *SilFrontendBase) ScopedSourceAPIStop(self ViperFrontendAPI,stop func(Verifier)bool) bool {
    if b==nil || self==nil || b.Self()!=self || b.sourceAPIPhaseSelf!=self ||
        b.fp_==nil || !b.fp_.sourceParserMode || !self.initialized() { return false }
    owner,known:=b.sourceStateFields()
    if !known { return false }
    if owner.verifier.IsDefined() {
        return stop!=nil && stop(owner.verifier.Get())
    }
    return true
}
