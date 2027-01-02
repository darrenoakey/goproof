// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
//
// Original selected ViperFrontendAPI.scala 2e251736 verify/stop and
// Silicon.scala 54203049 stop, actual selected executor source binding
// d92c89aa and integration run/Main effects c3488f81. Physical executor,
// backend operations, class errors and logger providers remain held.
package silicon

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/silver"
)

// Actual original Config option demands in the retained selected
// Silicon executor/prefix. No ordinary Option or native int projection.
func sourceDirectConfigFileValue(c *Config)(string,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return "",false }
    option,known:=owner.base.ScopedSiliconSourceFile()
    if !known { return "",false }
    return option.Apply()
}
func sourceDirectConfigIgnoreFileOption(c *Config)(sourceoption.Option[bool],bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return sourceoption.Option[bool]{},false }
    option,known:=owner.base.ScopedSiliconSourceIgnoreFile()
    if !known { return sourceoption.Option[bool]{},false }
    return option.ToOption()
}
func sourceDirectConfigTimeoutOption(c *Config)(sourceoption.Option[int32],bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return sourceoption.Option[int32]{},false }
    return owner.validations.timeout.timeout.ToOption()
}
func sourceDirectConfigTimeoutApply(c *Config)(int32,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return 0,false }
    return owner.validations.timeout.timeout.Apply()
}
func sourceDirectConfigDisableCatchingExceptions(c *Config)(bool,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return false,false }
    return owner.validations.reporting.disableCatchingExceptions.Apply()
}
func sourceDirectConfigAssertVerified(c *Config)bool {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return false }
    root,known:=owner.base.ScopedSiliconSourceRoot()
    if !known { return false }
    verified,known:=root.SourceScallopRootVerified()
    return known && verified // actual incomplete-build exception held
}
func sourceDirectConfigIdeModeAdvanced(c *Config)(bool,bool) {
    owner,known:=sourceDirectNativeConfigOwner(c)
    if !known { return false,false }
    option,known:=owner.base.ScopedSiliconSourceIdeModeAdvanced()
    if !known { return false,false }
    return option.Apply()
}

// Technical source executor-owner attachment. Actual physical
// executor/class/formatter/logging/Main run providers are retained in
// the existing witness. These specific previously unbound Config
// callback fields are bound only once to the true source owner.
func sourceDirectSiliconBindExecutorConfig(x *Silicon,w *sourceSiliconExecutorEffects,closeLog func(SymbExLogger[MemberSymbExLogger])bool) bool {
    if _,known:=sourceDirectSiliconOwner(x); !known { return false }
    if w==nil || w.self!=w || w.silicon!=x || w.prefix==nil ||
        w.prefix.self!=w.prefix || w.prefix.silicon!=x || w.prefix.config!=x.config_ { return false }
    if _,known:=sourceDirectNativeConfigOwner(x.config_); !known { return false }
    if w.prefix.file!=nil || w.prefix.ignoreFile!=nil || w.timeoutOption!=nil ||
        w.timeoutApply!=nil || w.disableCatchingExceptions!=nil || w.assertVerified!=nil ||
        w.ideModeAdvanced!=nil || w.closeSymbExLog!=nil || closeLog==nil { return false }
    owns:=func(config *Config)bool{return config!=nil && x.config_==config}
    w.prefix.file=func(c *Config)(string,bool){if !owns(c){return "",false};return sourceDirectConfigFileValue(c)}
    w.prefix.ignoreFile=func(c *Config)(sourceoption.Option[bool],bool){if !owns(c){return sourceoption.Option[bool]{},false};return sourceDirectConfigIgnoreFileOption(c)}
    w.timeoutOption=func(c *Config)(sourceoption.Option[int32],bool){if !owns(c){return sourceoption.Option[int32]{},false};return sourceDirectConfigTimeoutOption(c)}
    w.timeoutApply=func(c *Config)(int32,bool){if !owns(c){return 0,false};return sourceDirectConfigTimeoutApply(c)}
    w.disableCatchingExceptions=func(c *Config)(bool,bool){if !owns(c){return false,false};return sourceDirectConfigDisableCatchingExceptions(c)}
    w.assertVerified=func(c *Config)bool{return owns(c)&&sourceDirectConfigAssertVerified(c)}
    w.ideModeAdvanced=func(c *Config)(bool,bool){if !owns(c){return false,false};return sourceDirectConfigIdeModeAdvanced(c)}
    w.closeSymbExLog=closeLog
    return true
}

// Original ViperFrontendAPI.verify source phase driver, whose actual
// verification callback invokes the selected original one-argument
// Silicon.verify overload (canonical empty CFGs) on the same verifier.
// Native Silicon.Verify is never substituted.
func sourceDirectSiliconFrontendVerify(x *SiliconFrontendAPI,program *silver.Program,w *sourceSiliconExecutorEffects)(silver.VerificationResult,bool) {
    if x==nil { return nil,false }
    owner,known:=sourceDirectSiliconFrontendOwnerValue(&x.SiliconFrontendBase)
    if !known { return nil,false }
    initialized,known:=x.SilFrontendBase.ScopedSourceAPIInitialized(x)
    if !known || !initialized { return nil,false }
    verifier:=x.siliconInstance
    if _,known:=sourceDirectSiliconOwner(verifier); !known { return nil,false }
    if owner.verifyExecutor==nil {
        if !sourceDirectSiliconBindExecutorConfig(verifier,w,owner.effects.closeSymbExLog) || !w.known(verifier) { return nil,false }
        if !x.SilFrontendBase.ScopedSourceAPIBindVerification(x,verifier,
            func(actual silver.Verifier,p *silver.Program)(silver.VerificationResult,bool){
                selected,ok:=actual.(*Silicon)
                if !ok || selected!=verifier || selected!=x.siliconInstance { return nil,false }
                return sourceSiliconVerifySelectedDefaultCfgs(selected,p,w)
            }) { return nil,false }
        owner.verifyExecutor=w
    } else if owner.verifyExecutor!=w { return nil,false }
    return x.SilFrontendBase.ScopedSourceAPIVerify(x,program)
}

// Original Silicon.stop: verifier.stop if nonnull, then independent
// symbExLog getter/null and actual close. Default Main selected
// lifecycle only; positive analysis-aware source class remains held.
func sourceDirectSiliconStop(x *Silicon,closeLog func(SymbExLogger[MemberSymbExLogger])bool) bool {
    if _,known:=sourceDirectSiliconOwner(x); !known { return false }
    if x.verifier!=nil {
        main,ok:=x.verifier.(*DefaultMainVerifierImpl)
        if !ok || main==nil || !sourceMainVerifierLifecycle(&main.DefaultMainVerifierBase,"Stop") { return false }
    }
    if x.SymbExLog()!=nil {
        if closeLog==nil || !closeLog(x.SymbExLog()) { return false }
    }
    return true
}

// Original ViperFrontendAPI.stop uses the actual retained Some/None
// verifier state, independent of whether verify was ever demanded.
func sourceDirectSiliconFrontendStop(x *SiliconFrontendAPI) bool {
    if x==nil { return false }
    owner,known:=sourceDirectSiliconFrontendOwnerValue(&x.SiliconFrontendBase)
    if !known { return false }
    return x.SilFrontendBase.ScopedSourceAPIStop(x,func(verifier silver.Verifier)bool{
        selected,ok:=verifier.(*Silicon)
        return ok && selected==x.siliconInstance && sourceDirectSiliconStop(selected,owner.effects.closeSymbExLog)
    })
}
