// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Selected ViperServer 2fb14816 core/VerificationExecutionContext.scala
// abdc7bce27829c8f9b88f9bd024636dee64b5365, actorSystem and terminate.
// Physical actor, duration, Await, executor and Throwable effects are
// required original source owners. No shutdown or await is performed by
// this source-only port activity.
package core

import "gobra-direct/viper/deps/sourceoption"

type ScopedSourceVerificationTerminationEffects struct {
    IllegalStateExceptionClass func()bool
    IllegalStateException func(string)(any,bool)
    NoneModule func()bool
    AwaitModule func()bool
    ActorTerminate func(any)(any,sourceoption.Option[any],bool)
    FiniteDurationCompanion func()bool
    Milliseconds func()(any,bool)
    FiniteDuration func(int64,any)(any,sourceoption.Option[any],bool)
    AwaitReady func(any,any)(sourceoption.Option[any],bool)
    Shutdown func(any)(sourceoption.Option[any],bool)
    AwaitTermination func(any,int64,any)(bool,sourceoption.Option[any],bool)
}

// The original getter system.getOrElse(throw new IllegalStateException(...)).
// A selected None causes an actual represented Throwable, not a native
// panic or a nil actor substituted for the old system.
func(c *ScopedSourceVerificationContext) SourceActorSystem(w *ScopedSourceVerificationTerminationEffects)(any,sourceoption.Option[any],bool) {
    var no sourceoption.Option[any]
    if !c.known() || w==nil { return nil,no,false }
    if c.system.IsDefined() { return c.system.Get(),sourceoption.None[any](),true }
    if w.IllegalStateExceptionClass==nil || !w.IllegalStateExceptionClass() || w.IllegalStateException==nil { return nil,no,false }
    thrown,known:=w.IllegalStateException("actor system has been terminated")
    if !known || thrown==nil { return nil,no,false }
    return nil,sourceoption.Some[any](thrown),true
}

// Original terminate(timeoutMSec): actor getter; assign None; Await.ready
// evaluates oldSystem.terminate and FiniteDuration; executorService
// shutdown; independently executorService.awaitTermination. The result
// of the latter Boolean is discarded (original Unit return).
func(c *ScopedSourceVerificationContext) SourceTerminate(timeoutMSec int64,w *ScopedSourceVerificationTerminationEffects)(sourceoption.Option[any],bool) {
    var no sourceoption.Option[any]
    if !c.known() || w==nil { return no,false }
    old,thrown,known:=c.SourceActorSystem(w)
    if !known || !thrown.Known() || thrown.IsDefined() { return thrown,known }
    if w.NoneModule==nil || !w.NoneModule() { return no,false }
    c.system=sourceoption.None[any]()
    if w.AwaitModule==nil || !w.AwaitModule() || w.ActorTerminate==nil { return no,false }
    terminated,thrown,known:=w.ActorTerminate(old)
    if !known || !thrown.Known() || thrown.IsDefined() { return thrown,known }
    if w.FiniteDurationCompanion==nil || !w.FiniteDurationCompanion() || w.Milliseconds==nil { return no,false }
    millis,known:=w.Milliseconds()
    if !known || w.FiniteDuration==nil { return no,false }
    duration,thrown,known:=w.FiniteDuration(timeoutMSec,millis)
    if !known || !thrown.Known() || thrown.IsDefined() { return thrown,known }
    if w.AwaitReady==nil { return no,false }
    thrown,known=w.AwaitReady(terminated,duration)
    if !known || !thrown.Known() || thrown.IsDefined() { return thrown,known }
    service,known:=c.sourceExecutorService()
    if !known || w.Shutdown==nil { return no,false }
    thrown,known=w.Shutdown(service)
    if !known || !thrown.Known() || thrown.IsDefined() { return thrown,known }
    service,known=c.sourceExecutorService()
    if !known { return no,false }
    millis,known=w.Milliseconds()
    if !known || w.AwaitTermination==nil { return no,false }
    _,thrown,known=w.AwaitTermination(service,timeoutMSec,millis)
    return thrown,known
}
