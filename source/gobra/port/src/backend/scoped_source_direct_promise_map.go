// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Original Scala 2.13.18 concurrent/impl/Promise.scala bf1da294.
// Selected DefaultPromise.map and its actual Xform_map state transitions.
// Scala copyright EPFL and Lightbend, Apache License 2.0.
// Physical AtomicReference, ExecutionContext, class and throwable effects
// are mandatory actual providers; no ordinary future or Go scheduler.
package backend

import "gobra-direct/viper/deps/sourceoption"

// The erased source Try reference is retained through a failed Future.map
// and through the selected Xform_map's failed input branch.
type sourcePromiseState interface { sourcePromiseState() }
type sourcePromiseSuccess struct { self *sourcePromiseSuccess; value any }
type sourcePromiseFailure struct { self *sourcePromiseFailure; exception any }
func (*sourcePromiseSuccess) sourcePromiseState() {}
func (*sourcePromiseFailure) sourcePromiseState() {}

type sourcePromiseCallbacks interface { sourcePromiseState; sourcePromiseCallbacks() }
type sourcePromiseNoop struct { self *sourcePromiseNoop }
func (*sourcePromiseNoop) sourcePromiseState() {}
func (*sourcePromiseNoop) sourcePromiseCallbacks() {}
type sourcePromiseManyCallbacks struct { self *sourcePromiseManyCallbacks; first *sourcePromiseMapTransformation; rest sourcePromiseCallbacks }
func (*sourcePromiseManyCallbacks) sourcePromiseState() {}
func (*sourcePromiseManyCallbacks) sourcePromiseCallbacks() {}

// Actual inherited AtomicReference owner. The callbacks are the original
// get/CAS operations on that same receiver, not simulated state.
type sourcePromiseAtomicReference struct {
    self *sourcePromiseAtomicReference
    owner *sourceDefaultPromise
    get func()(sourcePromiseState,bool)
    compareAndSet func(sourcePromiseState,sourcePromiseState)(bool,bool)
}
type sourceDefaultPromise struct {
    self *sourceDefaultPromise
    atomic *sourcePromiseAtomicReference
    mapOwner *sourcePromiseMapTransformation
}
func(p *sourceDefaultPromise) known()bool {
    return p!=nil && p.self==p && p.atomic!=nil && p.atomic.self==p.atomic && p.atomic.owner==p && p.atomic.get!=nil && p.atomic.compareAndSet!=nil && (p.mapOwner==nil || (p.mapOwner.self==p.mapOwner && &p.mapOwner.promise==p))
}

type sourcePromiseMapEffects struct {
    noop *sourcePromiseNoop
    transformationClass func()bool
    prepare func(any)(any,bool)
    newAtomic func(*sourceDefaultPromise,sourcePromiseState)(*sourcePromiseAtomicReference,bool)
    // Exact execute(this) may produce a real Scala Throwable, never a
    // technical unqualification converted to a Throwable.
    execute func(any,*sourcePromiseMapTransformation)(sourceoption.Option[any],bool)
    successCompanion func()bool
    failureCompanion func()bool
    // Original handleFailure/resolve and actual thread/exception bindings
    // supplied by their owner. No native panic recovery or substitution.
    handleFailure func(*sourcePromiseMapTransformation,any,any)(sourceoption.Option[any],bool)
}

type sourcePromiseMapTransformation struct {
    self *sourcePromiseMapTransformation
    promise sourceDefaultPromise
    fun func(any)(any,sourceoption.Option[any],bool)
    ec any
    arg sourcePromiseState
    xform int32
    effects *sourcePromiseMapEffects
}
func (*sourcePromiseMapTransformation) sourcePromiseState() {}
func (*sourcePromiseMapTransformation) sourcePromiseCallbacks() {}
const sourcePromiseXformMap int32=1

func newSourcePromiseMapTransformation(f func(any)(any,sourceoption.Option[any],bool),ec any,w *sourcePromiseMapEffects)(*sourcePromiseMapTransformation,bool) {
    if w==nil || w.transformationClass==nil || !w.transformationClass() || w.prepare==nil { return nil,false }
    prepared,known:=w.prepare(ec)
    if !known || w.noop==nil || w.noop.self!=w.noop || w.newAtomic==nil { return nil,false }
    t:=&sourcePromiseMapTransformation{fun:f,ec:prepared,xform:sourcePromiseXformMap,effects:w}
    t.self=t
    t.promise=sourceDefaultPromise{self:&t.promise,mapOwner:t}
    atomic,known:=w.newAtomic(&t.promise,w.noop)
    if !known { return nil,false }
    t.promise.atomic=atomic
    if !t.promise.known() { return nil,false }
    return t,true
}

func sourcePromiseKnownResolved(v sourcePromiseState)bool {
    switch x:=v.(type) {
    case *sourcePromiseSuccess: return x!=nil&&x.self==x
    case *sourcePromiseFailure: return x!=nil&&x.self==x
    }
    return false
}

// Original map snapshots state before deciding whether to allocate a
// Transformation. Already failed map returns this exact Future receiver.
func sourceDefaultPromiseMap(p *sourceDefaultPromise,f func(any)(any,sourceoption.Option[any],bool),ec any,w *sourcePromiseMapEffects)(*sourceDefaultPromise,sourceoption.Option[any],bool) {
    if !p.known() { return nil,sourceoption.Option[any]{},false }
    state,known:=p.atomic.get()
    if !known { return nil,sourceoption.Option[any]{},false }
    if failed,ok:=state.(*sourcePromiseFailure);ok {
        if failed==nil || failed.self!=failed { return nil,sourceoption.Option[any]{},false }
        return p,sourceoption.None[any](),true
    }
    t,known:=newSourcePromiseMapTransformation(f,ec,w)
    if !known { return nil,sourceoption.Option[any]{},false }
    thrown,known:=sourcePromiseDispatchOrAdd(p,state,t)
    if !known || !thrown.Known() || thrown.IsDefined() { return nil,thrown,known }
    return &t.promise,thrown,true
}

// Qualification of the original concrete callback state before any
// physical CAS. A foreign/forged Noop or callback or a cyclic technical
// chain is not an original Callback state. Noop is legal only as the
// whole state, never a member of ManyCallbacks.
func sourcePromiseMapCallbackKnown(t *sourcePromiseMapTransformation,noop *sourcePromiseNoop)bool {
    return t!=nil && t.self==t && t.xform==sourcePromiseXformMap && t.effects!=nil && t.effects.noop==noop &&
        noop!=nil && noop.self==noop && t.promise.mapOwner==t && t.promise.known()
}
func sourcePromiseCallbacksKnown(c sourcePromiseCallbacks,noop *sourcePromiseNoop,allowNoop bool)bool {
    if noop==nil || noop.self!=noop { return false }
    seen:=make(map[*sourcePromiseManyCallbacks]struct{})
    for {
        switch v:=c.(type) {
        case *sourcePromiseNoop:
            return allowNoop && v==noop
        case *sourcePromiseMapTransformation:
            return sourcePromiseMapCallbackKnown(v,noop)
        case *sourcePromiseManyCallbacks:
            if v==nil || v.self!=v || !sourcePromiseMapCallbackKnown(v.first,noop) { return false }
            if _,exists:=seen[v]; exists { return false }
            seen[v]=struct{}{}
            c=v.rest
            allowNoop=false
        default:
            return false
        }
    }
}

// Original dispatchOrAddCallbacks. Only map Transformation, ManyCallbacks,
// Noop and completed Try states admitted. Link is a separate held source
// dependency, not treated as incomplete or as completed.
func sourcePromiseDispatchOrAdd(p *sourceDefaultPromise,state sourcePromiseState,t *sourcePromiseMapTransformation)(sourceoption.Option[any],bool) {
    if !p.known() || t==nil || t.effects==nil || !sourcePromiseMapCallbackKnown(t,t.effects.noop) { return sourceoption.Option[any]{},false }
    for {
        if sourcePromiseKnownResolved(state) {
            thrown,known:=sourcePromiseSubmitMap(t,state)
            return thrown,known
        }
        callbacks,ok:=state.(sourcePromiseCallbacks)
        if !ok || !sourcePromiseCallbacksKnown(callbacks,t.effects.noop,true) { return sourceoption.Option[any]{},false }
        var next sourcePromiseState=t
        if callbacks!=t.effects.noop {
            // Original prepend concatCallbacks(left newly allocated
            // Transformation, right prior callbacks).
            m:=&sourcePromiseManyCallbacks{first:t,rest:callbacks}; m.self=m; next=m
        }
        changed,known:=p.atomic.compareAndSet(state,next)
        if !known { return sourceoption.Option[any]{},false }
        if changed { return sourceoption.None[any](),true }
        state,known=p.atomic.get()
        if !known { return sourceoption.Option[any]{},false }
    }
}

func sourcePromiseSubmitMap(t *sourcePromiseMapTransformation,resolved sourcePromiseState)(sourceoption.Option[any],bool) {
    if t==nil || t.effects==nil || !sourcePromiseMapCallbackKnown(t,t.effects.noop) || !sourcePromiseKnownResolved(resolved) || t.effects.execute==nil { return sourceoption.Option[any]{},false }
    t.arg=resolved
    ec:=t.ec
    thrown,known:=t.effects.execute(ec,t)
    if !known || !thrown.Known() { return sourceoption.Option[any]{},false }
    if thrown.IsDefined() {
        t.fun=nil; t.arg=nil; t.ec=nil
        if t.effects.handleFailure==nil { return sourceoption.Option[any]{},false }
        return t.effects.handleFailure(t,thrown.Get(),ec)
    }
    return sourceoption.None[any](),true
}

func sourcePromiseSubmitCallbacks(c sourcePromiseCallbacks,resolved sourcePromiseState,noop *sourcePromiseNoop)(sourceoption.Option[any],bool) {
    if !sourcePromiseCallbacksKnown(c,noop,false) { return sourceoption.Option[any]{},false }
    for {
        switch m:=c.(type) {
        case *sourcePromiseManyCallbacks:
            if m==nil || m.self!=m { return sourceoption.Option[any]{},false }
            thrown,known:=sourcePromiseSubmitMap(m.first,resolved)
            if !known || !thrown.Known() || thrown.IsDefined() { return thrown,known }
            c=m.rest
        case *sourcePromiseMapTransformation:
            return sourcePromiseSubmitMap(m,resolved)
        default:
            return sourceoption.Option[any]{},false
        }
    }
}

// Actual tryComplete0 with pre-resolved Try, map-scope non-Link states.
func sourcePromiseTryComplete0(p *sourceDefaultPromise,state,resolved sourcePromiseState,noop *sourcePromiseNoop)(bool,sourceoption.Option[any],bool) {
    if !p.known() || !sourcePromiseKnownResolved(resolved) || noop==nil || noop.self!=noop { return false,sourceoption.Option[any]{},false }
    for {
        if sourcePromiseKnownResolved(state) { return false,sourceoption.None[any](),true }
        c,ok:=state.(sourcePromiseCallbacks)
        if !ok || !sourcePromiseCallbacksKnown(c,noop,true) { return false,sourceoption.Option[any]{},false }
        changed,known:=p.atomic.compareAndSet(state,resolved)
        if !known { return false,sourceoption.Option[any]{},false }
        if changed {
            if c!=noop {
                thrown,known:=sourcePromiseSubmitCallbacks(c,resolved,noop)
                if !known || !thrown.Known() || thrown.IsDefined() { return false,thrown,known }
            }
            return true,sourceoption.None[any](),true
        }
        state,known=p.atomic.get()
        if !known { return false,sourceoption.Option[any]{},false }
    }
}

// Original Transformation.run selected Xform_map. Save _arg/_fun/_ec,
// clear them, then perform only Success(fun(v.get)) or same failed input.
// Actual thrown outcomes route to original handleFailure, not Go recover.
func sourcePromiseRunMap(t *sourcePromiseMapTransformation)(sourceoption.Option[any],bool) {
    if t==nil || t.self!=t || t.xform!=sourcePromiseXformMap || !t.promise.known() || t.effects==nil { return sourceoption.Option[any]{},false }
    v,fun,ec:=t.arg,t.fun,t.ec
    t.fun=nil; t.arg=nil; t.ec=nil
    resolved:=v
    switch s:=v.(type) {
    case *sourcePromiseSuccess:
        if s==nil || s.self!=s || fun==nil || t.effects.successCompanion==nil || !t.effects.successCompanion() { return sourceoption.Option[any]{},false }
        value,thrown,known:=fun(s.value)
        if !known || !thrown.Known() { return sourceoption.Option[any]{},false }
        if thrown.IsDefined() {
            if t.effects.handleFailure==nil { return sourceoption.Option[any]{},false }
            return t.effects.handleFailure(t,thrown.Get(),ec)
        }
        success:=&sourcePromiseSuccess{value:value}; success.self=success; resolved=success
    case *sourcePromiseFailure:
        if s==nil || s.self!=s { return sourceoption.Option[any]{},false }
    default:
        return sourceoption.Option[any]{},false
    }
    state,known:=t.promise.atomic.get()
    if !known { return sourceoption.Option[any]{},false }
    _,thrown,known:=sourcePromiseTryComplete0(&t.promise,state,resolved,t.effects.noop)
    if !known || !thrown.Known() { return sourceoption.Option[any]{},false }
    if thrown.IsDefined() {
        if t.effects.handleFailure==nil { return sourceoption.Option[any]{},false }
        return t.effects.handleFailure(t,thrown.Get(),ec)
    }
    return sourceoption.None[any](),true
}
