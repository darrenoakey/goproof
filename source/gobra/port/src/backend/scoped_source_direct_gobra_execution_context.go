// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Original Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06
// util/GobraExecutionContext.scala 0dc9c9cf, selected ViperServer 2fb14816
// VerificationExecutionContext.scala abdc7bce, Scala 2.13.18
// ExecutionContext.scala b132e2de inherited prepare.
// Actual selected DefaultGobraExecutionContext, same superclass receiver;
// physical module/default/actor/executor/thread owners required.
package backend

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/server/core"
)

type sourceDefaultGobraExecutionContext struct {
    self *sourceDefaultGobraExecutionContext
    base *core.ScopedSourceVerificationContext
}

// Actual constructor default getters of DefaultVerificationExecutionContext.
// Their original default values are known but no invented module access
// or compiler-generated call shape is substituted for their owner.
type sourceDefaultGobraExecutionContextEffects struct {
    class func()bool
    defaultActorSystemName func()(string,bool)
    defaultThreadNamePrefix func()(string,bool)
    defaultThreadPoolSize func()(sourceoption.Option[int32],bool)
    base core.ScopedSourceVerificationContextEffects
}

func(x *sourceDefaultGobraExecutionContext) known()bool {
    if x==nil || x.self!=x || x.base==nil { return false }
    actual,known:=x.base.Prepare()
    return known && actual==x
}

func newSourceDefaultGobraExecutionContext(w sourceDefaultGobraExecutionContextEffects)(*sourceDefaultGobraExecutionContext,bool) {
    if w.class==nil || !w.class() { return nil,false }
    x:=&sourceDefaultGobraExecutionContext{}; x.self=x
    if w.defaultActorSystemName==nil { return nil,false }
    actor,known:=w.defaultActorSystemName()
    if !known || actor!="Actor_System" || w.defaultThreadNamePrefix==nil { return nil,false }
    prefix,known:=w.defaultThreadNamePrefix()
    if !known || prefix!="thread" || w.defaultThreadPoolSize==nil { return nil,false }
    threads,known:=w.defaultThreadPoolSize()
    if !known || !threads.Known() || !threads.IsEmpty() { return nil,false }

    // Technical binding of the inherited base view to this exact original
    // subclass object. No ordinary native context is constructed.
    if w.base.BindActualSelf!=nil || w.base.KnownActualSelf!=nil { return nil,false }
    w.base.BindActualSelf=func(actual any,base *core.ScopedSourceVerificationContext)bool {
        v,ok:=actual.(*sourceDefaultGobraExecutionContext)
        if !ok || v!=x || v.self!=v || v.base!=nil || base==nil { return false }
        v.base=base
        return true
    }
    w.base.KnownActualSelf=func(actual any,base *core.ScopedSourceVerificationContext)bool {
        v,ok:=actual.(*sourceDefaultGobraExecutionContext)
        return ok && v==x && v.self==v && v.base==base && base!=nil
    }
    base,known:=core.NewScopedSourceVerificationContext(x,actor,prefix,threads,&w.base)
    if !known || base!=x.base || !x.known() { return nil,false }
    return x,true
}

// The original DefaultGobraExecutionContext inherits prepare, execute
// and reportFailure. Bind actual selected Promise operations to that same
// receiver; an existing independent owner may not silently be replaced.
func sourceBindGobraPromiseExecutionContext(x *sourceDefaultGobraExecutionContext,
    maps *sourcePromiseMapEffects,failures *sourcePromiseThrowableEffects)bool {
    if !x.known() || maps==nil || failures==nil || failures.self!=failures ||
        maps.prepare!=nil || maps.execute!=nil || failures.reportFailure!=nil { return false }
    maps.prepare=func(ec any)(any,bool) {
        owner,ok:=ec.(*sourceDefaultGobraExecutionContext)
        if !ok || owner!=x || !owner.known() { return nil,false }
        return owner.base.Prepare()
    }
    maps.execute=func(ec any,runnable *sourcePromiseMapTransformation)(sourceoption.Option[any],bool) {
        owner,ok:=ec.(*sourceDefaultGobraExecutionContext)
        if !ok || owner!=x || !owner.known() || runnable==nil || runnable.self!=runnable || runnable.effects!=maps { return sourceoption.Option[any]{},false }
        return owner.base.Execute(runnable)
    }
    failures.reportFailure=func(ec,cause any)(sourceoption.Option[any],bool) {
        owner,ok:=ec.(*sourceDefaultGobraExecutionContext)
        if !ok || owner!=x || !owner.known() { return sourceoption.Option[any]{},false }
        return owner.base.ReportFailure(cause)
    }
    return true
}
