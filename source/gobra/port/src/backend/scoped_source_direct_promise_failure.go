// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Original Scala 2.13.18 concurrent/impl/Promise.scala bf1da294,
// util/control/NonFatal.scala 80d8812a, runtime/NonLocalReturnControl.scala
// 8abd4850; concurrent/package.scala e3bbb119 (ExecutionException alias).
// Scala copyright EPFL and Lightbend, Apache License 2.0.
// OpenJDK jdk-21+35 ExecutionException.java 71e7a710, classpath exception.
// Selected original resolve and Xform_map handleFailure bodies only.
// Actual class tests, Throwable constructor, thread and reporting effects
// are required. No ordinary native exception conversion or scheduler.
package backend

import "gobra-direct/viper/deps/sourceoption"

type sourcePromiseThrowableEffects struct {
    self *sourcePromiseThrowableEffects
    nonFatalModule func()bool
    isVirtualMachineError func(any)(bool,bool)
    isThreadDeath func(any)(bool,bool)
    isInterruptedException func(any)(bool,bool)
    isLinkageError func(any)(bool,bool)
    isControlThrowable func(any)(bool,bool)
    isError func(any)(bool,bool)
    isNonLocalReturnControl func(any)(bool,bool)
    nonLocalReturnValue func(any)(any,bool)
    executionExceptionClass func()bool
    executionException func(string,any)(any,bool)
    requireNonNull func(sourcePromiseState)bool
    successCompanion func()bool
    failureCompanion func()bool
    currentThread func()(any,bool)
    interrupt func(any)bool
    reportFailure func(any,any)(sourceoption.Option[any],bool)
}

// NonFatal.apply's exact alternative order; a matched exclusion never
// demands the remaining type tests. No fallback to Go error/string types.
func sourcePromiseNonFatal(t any,w *sourcePromiseThrowableEffects)(bool,bool) {
    if w==nil || w.self!=w || w.nonFatalModule==nil || !w.nonFatalModule() { return false,false }
    for _,test:=range []func(any)(bool,bool){w.isVirtualMachineError,w.isThreadDeath,w.isInterruptedException,w.isLinkageError,w.isControlThrowable} {
        if test==nil { return false,false }
        matched,known:=test(t)
        if !known { return false,false }
        if matched { return false,true }
    }
    return true,true
}

func sourcePromiseNewFailure(t any,w *sourcePromiseThrowableEffects)(*sourcePromiseFailure,bool) {
    if w.failureCompanion==nil || !w.failureCompanion() { return nil,false }
    f:=&sourcePromiseFailure{exception:t}; f.self=f
    return f,true
}

// Promise.resolve is a separate actual source operation. Success and
// ordinary Failure retain the identical input Try reference. Only the
// exact original special classes take the NonLocalReturnControl or boxed
// ExecutionException route.
func sourcePromiseResolve(value sourcePromiseState,w *sourcePromiseThrowableEffects)(sourcePromiseState,bool) {
    if w==nil || w.self!=w || w.requireNonNull==nil || !w.requireNonNull(value) { return nil,false }
    if s,ok:=value.(*sourcePromiseSuccess);ok {
        if s==nil || s.self!=s { return nil,false }
        return value,true
    }
    f,ok:=value.(*sourcePromiseFailure)
    if !ok || f==nil || f.self!=f { return nil,false }
    t:=f.exception
    special:=false
    for _,test:=range []func(any)(bool,bool){w.isControlThrowable,w.isInterruptedException,w.isError} {
        if test==nil { return nil,false }
        matched,known:=test(t)
        if !known { return nil,false }
        if matched { special=true; break }
    }
    if !special { return value,true }
    if w.isNonLocalReturnControl==nil { return nil,false }
    nonLocal,known:=w.isNonLocalReturnControl(t)
    if !known { return nil,false }
    if nonLocal {
        if w.successCompanion==nil || !w.successCompanion() || w.nonLocalReturnValue==nil { return nil,false }
        v,known:=w.nonLocalReturnValue(t)
        if !known { return nil,false }
        s:=&sourcePromiseSuccess{value:v}; s.self=s
        return s,true
    }
    if w.failureCompanion==nil || !w.failureCompanion() || w.executionExceptionClass==nil || !w.executionExceptionClass() || w.executionException==nil { return nil,false }
    boxed,known:=w.executionException("Boxed Exception",t)
    if !known { return nil,false }
    result:=&sourcePromiseFailure{exception:boxed}; result.self=result
    return result,true
}

// Original Transformation.handleFailure selected Xform_map. Note the
// state get() is evaluated before resolve(Failure(t)); interrupted check
// precedes NonFatal and the current thread is fetched only if completed.
func sourcePromiseMapHandleFailure(t *sourcePromiseMapTransformation,thrown,ec any,w *sourcePromiseThrowableEffects)(sourceoption.Option[any],bool) {
    if t==nil || t.self!=t || t.xform!=sourcePromiseXformMap || !t.promise.known() || t.effects==nil || w==nil || w.self!=w || w.isInterruptedException==nil { return sourceoption.Option[any]{},false }
    interrupted,known:=w.isInterruptedException(thrown)
    if !known { return sourceoption.Option[any]{},false }
    if !interrupted {
        nonFatal,known:=sourcePromiseNonFatal(thrown,w)
        if !known { return sourceoption.Option[any]{},false }
        if !nonFatal { return sourceoption.Some[any](thrown),true }
    }
    state,known:=t.promise.atomic.get()
    if !known { return sourceoption.Option[any]{},false }
    failed,known:=sourcePromiseNewFailure(thrown,w)
    if !known { return sourceoption.Option[any]{},false }
    resolved,known:=sourcePromiseResolve(failed,w)
    if !known { return sourceoption.Option[any]{},false }
    completed,propagated,known:=sourcePromiseTryComplete0(&t.promise,state,resolved,t.effects.noop)
    if !known || !propagated.Known() || propagated.IsDefined() { return propagated,known }
    if completed && interrupted {
        if w.currentThread==nil { return sourceoption.Option[any]{},false }
        thread,known:=w.currentThread()
        if !known || w.interrupt==nil || !w.interrupt(thread) { return sourceoption.Option[any]{},false }
    }
    // Xform_map differs from foreach/onComplete; report only if this
    // transformation was not completed.
    if !completed {
        if w.reportFailure==nil { return sourceoption.Option[any]{},false }
        return w.reportFailure(ec,thrown)
    }
    return sourceoption.None[any](),true
}

// Retain actual source handleFailure on the same selected map witness.
// An existing independent handler is not silently replaced.
func sourcePromiseBindMapFailure(w *sourcePromiseMapEffects,f *sourcePromiseThrowableEffects)bool {
    if w==nil || w.handleFailure!=nil || f==nil || f.self!=f { return false }
    w.handleFailure=func(t *sourcePromiseMapTransformation,thrown,ec any)(sourceoption.Option[any],bool) {
        if t==nil || t.effects!=w { return sourceoption.Option[any]{},false }
        return sourcePromiseMapHandleFailure(t,thrown,ec,f)
    }
    return true
}
