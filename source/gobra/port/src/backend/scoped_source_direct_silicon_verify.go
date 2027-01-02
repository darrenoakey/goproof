// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Original Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// backend/Silicon.scala fbf658e596a85034b8c11cdff0ede0cc33120f6f.
// Selected Future body only, with actual retained source frontend.
// Unknown technical outcomes are not Scala Throwable values.
package backend

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silicon"
    vpr "gobra-direct/viper/silver"
)

type sourceDirectGobraSiliconOwner struct {
    self *Silicon
    args sourcewriterlist.List[string]
}

func newSourceDirectGobraSilicon(args sourcewriterlist.List[string]) (*Silicon,bool) {
    if !args.Known() { return nil,false }
    s:=&Silicon{}
    s.sourceDirect=&sourceDirectGobraSiliconOwner{self:s,args:args}
    return s,true
}

// E is the actual Scala Either[NegativeVerifierResult, VerificationResult]
// owner. Future/Scalaz construction remains a separate actual owner demand;
// this body never schedules by itself. Physical providers are not supplied
// by the ordinary Go backend.
type sourceDirectGobraSiliconBodyEffects[E any] struct {
    frontend *silicon.ScopedSourceSiliconFrontendBinding
    currentTimeMillis func()(int64,bool)
    // Actual stable case Success (module/equality) before Failure pattern.
    successPattern func(vpr.VerificationResult)(bool,bool)
    successMessageCompanion func()bool
    failureMessageCompanion func()bool
    // Actual original selected f@Failure(_) extractor qualification.
    // Compiler-optimized case pattern vs generated unapply/Some must
    // be supplied by the exact original owner, never assumed here.
    failurePattern func(*vpr.Failure,sourcewriterlist.List[vpr.AbstractError])(bool,bool)
    rightCompanion func()bool
    right func(vpr.VerificationResult)(E,bool)
    report func(vpr.Reporter,vpr.Message)bool
    isUnsatisfiedLinkError func(any)(bool,bool)
    isThrowable func(any)(bool,bool)
    systemErr func()(any,bool)
    println func(any,string)bool
    failureClass func()bool
    emptyErrors func()(sourcewriterlist.List[vpr.AbstractError],bool)
}

type sourceDirectGobraSiliconBodyOutcome[E any] struct {
    value E
    thrown sourceoption.Option[any]
}

func sourceDirectGobraSiliconRight[E any](r vpr.VerificationResult,w *sourceDirectGobraSiliconBodyEffects[E]) (sourceDirectGobraSiliconBodyOutcome[E],bool) {
    var no sourceDirectGobraSiliconBodyOutcome[E]
    if w.rightCompanion==nil || !w.rightCompanion() || w.right==nil { return no,false }
    value,known:=w.right(r)
    if !known { return no,false }
    return sourceDirectGobraSiliconBodyOutcome[E]{value:value,thrown:sourceoption.None[any]()},true
}

// Catch only an actual represented source thrown reference. In particular,
// an unavailable selected frontend/verify/stop is not an UnsatisfiedLinkError.
func sourceDirectGobraSiliconCatch[E any](thrown sourceoption.Option[any],w *sourceDirectGobraSiliconBodyEffects[E]) (sourceDirectGobraSiliconBodyOutcome[E],bool) {
    var no sourceDirectGobraSiliconBodyOutcome[E]
    if !thrown.Known() || thrown.IsEmpty() || w.isUnsatisfiedLinkError==nil { return no,false }
    e:=thrown.Get()
    link,known:=w.isUnsatisfiedLinkError(e)
    if !known { return no,false }
    if link {
        if w.systemErr==nil { return no,false }
        err,known:=w.systemErr()
        if !known || w.println==nil || !w.println(err,"Couldn't find Z3 java API. No libz3java in java.library.path") { return no,false }
        if w.rightCompanion==nil || !w.rightCompanion() || w.failureClass==nil || !w.failureClass() || w.emptyErrors==nil { return no,false }
        errors,known:=w.emptyErrors()
        if !known || !errors.Known() || !errors.IsEmpty() { return no,false }
        f,known:=vpr.ScopedSourceSiliconFailureErrors(errors)
        if !known || w.right==nil { return no,false }
        right,known:=w.right(f)
        if !known { return no,false }
        return sourceDirectGobraSiliconBodyOutcome[E]{value:right,thrown:sourceoption.None[any]()},true
    }
    if w.isThrowable==nil { return no,false }
    throwable,known:=w.isThrowable(e)
    if !known || !throwable { return no,false }
    return sourceDirectGobraSiliconBodyOutcome[E]{thrown:thrown},true
}

func sourceDirectGobraSiliconFutureBody[E any](s *Silicon,rep vpr.Reporter,program *vpr.Program,w *sourceDirectGobraSiliconBodyEffects[E]) (sourceDirectGobraSiliconBodyOutcome[E],bool) {
    var no sourceDirectGobraSiliconBodyOutcome[E]
    if s==nil || s.sourceDirect==nil || s.sourceDirect.self!=s || !s.sourceDirect.args.Known() || w==nil { return no,false }
    // Constructor and start time lie outside the original try expression.
    token,known:=silicon.ScopedSourceSiliconFrontendNewDemand(w.frontend)
    if !known { return no,false }
    api,known:=silicon.ScopedSourceSiliconFrontendConstruct(token,rep)
    if !known || w.currentTimeMillis==nil { return no,false }
    start,known:=w.currentTimeMillis()
    if !known { return no,false }
    thrown,known:=silicon.ScopedSourceSiliconFrontendInitialize(api,s.sourceDirect.args)
    if !known || !thrown.Known() { return no,false }
    if thrown.IsDefined() {
        actual,known:=sourceoption.CovariantView[silicon.ScopedSourceSiliconFrontendThrowable,any](thrown)
        if !known { return no,false }
        return sourceDirectGobraSiliconCatch(actual,w)
    }
    result,known:=silicon.ScopedSourceSiliconFrontendVerify(api,program)
    if !known || !silicon.ScopedSourceSiliconFrontendStop(api) { return no,false }

    // Original report receiver and the selected message companion, followed
    // by independent verifier/name and currentTimeMillis argument demands.
    var message vpr.Message
    if w.successPattern==nil { return no,false }
    success,known:=w.successPattern(result)
    if !known { return no,false }
    if success {
        if result!=vpr.Success || w.successMessageCompanion==nil || !w.successMessageCompanion() { return no,false }
        v,known:=silicon.ScopedSourceSiliconFrontendVerifier(api)
        if !known { return no,false }
        name:=v.Name()
        now,known:=w.currentTimeMillis()
        if !known { return no,false }
        message=vpr.NewOverallSuccessMessage(name,vpr.Time(now-start))
    } else if f,ok:=result.(*vpr.Failure); ok {
        errors,known:=vpr.ScopedSourceVerificationFailureErrors(f)
        if !known || w.failurePattern==nil { return no,false }
        matched,known:=w.failurePattern(f,errors)
        if !known || !matched { return no,false }
        if w.failureMessageCompanion==nil || !w.failureMessageCompanion() { return no,false }
        v,known:=silicon.ScopedSourceSiliconFrontendVerifier(api)
        if !known { return no,false }
        name:=v.Name()
        now,known:=w.currentTimeMillis()
        if !known { return no,false }
        message=vpr.NewOverallFailureMessage(name,vpr.Time(now-start),f)
    } else {
        // Actual MatchError/other thrown categories not provided here.
        return no,false
    }
    if w.report==nil || !w.report(rep,message) { return no,false }
    return sourceDirectGobraSiliconRight(result,w)
}
