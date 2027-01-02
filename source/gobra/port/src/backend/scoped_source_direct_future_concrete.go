// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Original Gobra baa53cce backend/Silicon.scala fbf658e5;
// Scala 2.13.18 concurrent/Future.scala 2701ee46,
// concurrent/Promise.scala cf3f2354, concurrent/impl/Promise.scala bf1da294;
// Scalaz 7.3.7 std/Future.scala 3edae049, EitherT.scala b32475f5.
// Concrete selected Future.unit and DefaultPromise.map composition, using
// the same actual source promise lower for both original map occurrences.
// Physical earlier module initialization and execution providers held.
package backend

import (
    "gobra-direct/viper/deps/sourceoption"
    vpr "gobra-direct/viper/silver"
)

type sourceBackendFutureUnitEffects struct {
    // The preceding original Future singleton initializers must actually
    // have completed. This route is its unit val initializer only.
    precedingInitializers func()bool
    boxedUnit func()(any,bool)
    successCompanion func()bool
    promiseCompanion func()bool
    defaultPromiseClass func()bool
    atomic func(*sourceDefaultPromise,sourcePromiseState)(*sourcePromiseAtomicReference,bool)
    failure *sourcePromiseThrowableEffects
}
type sourceBackendFutureModuleOwner struct {
    self *sourceBackendFutureModuleOwner
    unit *sourceDefaultPromise
}

// Original Promise.fromTry(result) = new impl.Promise.DefaultPromise(result)
// with resolve(result) before inherited AtomicReference construction.
// DefaultPromise.future is this, represented by the very same owner.
func sourceBackendPromiseFromTry(value sourcePromiseState,w *sourceBackendFutureUnitEffects)(*sourceDefaultPromise,bool) {
    if w==nil || w.promiseCompanion==nil || !w.promiseCompanion() || w.defaultPromiseClass==nil || !w.defaultPromiseClass() { return nil,false }
    resolved,known:=sourcePromiseResolve(value,w.failure)
    if !known || w.atomic==nil { return nil,false }
    p:=&sourceDefaultPromise{}; p.self=p
    ref,known:=w.atomic(p,resolved)
    if !known { return nil,false }
    p.atomic=ref
    if !p.known() { return nil,false }
    return p,true
}

// Original Future.unit = fromTry(Success(())), initialized once on the
// actual Future owner, before any selected Future.apply body scheduling.
func sourceBackendInitFutureUnit(m *sourceBackendFutureModuleOwner,w *sourceBackendFutureUnitEffects)bool {
    if m==nil || m.self!=m || m.unit!=nil || w==nil || w.precedingInitializers==nil || !w.precedingInitializers() || w.successCompanion==nil || !w.successCompanion() || w.boxedUnit==nil { return false }
    value,known:=w.boxedUnit()
    if !known { return false }
    success:=&sourcePromiseSuccess{value:value}; success.self=success
    unit,known:=sourceBackendPromiseFromTry(success,w)
    if !known { return false }
    m.unit=unit
    return true
}

type sourceBackendFutureInstance struct {
    self *sourceBackendFutureInstance
    ec any // original retained implicit ExecutionContext
}
type sourceBackendConcreteFutureEffects struct {
    eitherTCompanion func()bool
    // Original Future module accessor must provide that initialized
    // singleton owner, not manufacture a completed native future.
    futureModule func()(*sourceBackendFutureModuleOwner,bool)
    scalazModule func()bool
    futureInstanceClass func()bool
    // Actual inherited trait initialization of this FutureInstance.
    futureInstanceParents func(*sourceBackendFutureInstance)bool
    // Actual same selected map lower, physical EC/AtomicReference bound
    // by its owner, not a native util.Future substitute.
    maps *sourcePromiseMapEffects
    disjunction *sourceBackendDisjunctionEffects
}

func newSourceBackendFutureInstance(ec any,w *sourceBackendConcreteFutureEffects)(*sourceBackendFutureInstance,bool) {
    if w.futureInstanceClass==nil || !w.futureInstanceClass() { return nil,false }
    f:=&sourceBackendFutureInstance{ec:ec}; f.self=f
    if w.futureInstanceParents==nil || !w.futureInstanceParents(f) { return nil,false }
    return f,true
}

// Exact selected Gobra Future scheduling through the actual two Promise
// maps. Known source Throwable returned from either actual map remains
// that throwable outside Future.apply/fromEither, rather than an ordinary
// failed future synthesized at the call site.
func sourceDirectGobraSiliconVerifyConcrete(s *Silicon,rep vpr.Reporter,program *vpr.Program,executor any,
    body sourceDirectGobraSiliconBodyEffects[sourceBackendEither],w *sourceBackendConcreteFutureEffects)(*sourceBackendEitherT[*sourceDefaultPromise],sourceoption.Option[any],bool) {
    var no sourceoption.Option[any]
    if s==nil || s.sourceDirect==nil || s.sourceDirect.self!=s || w==nil || w.eitherTCompanion==nil || !w.eitherTCompanion() { return nil,no,false }
    if w.futureModule==nil { return nil,no,false }
    module,known:=w.futureModule()
    if !known || module==nil || module.self!=module || !module.unit.known() || body.right!=nil { return nil,no,false }
    body.right=func(value vpr.VerificationResult)(sourceBackendEither,bool) { return newSourceBackendRight(value),true }
    future,thrown,known:=sourceDefaultPromiseMap(module.unit,func(any)(any,sourceoption.Option[any],bool) {
        outcome,known:=sourceDirectGobraSiliconFutureBody(s,rep,program,&body)
        if !known { return nil,no,false }
        value,thrown,known:=sourceBackendFutureBodyValue(outcome)
        return value,thrown,known
    },executor,w.maps)
    if !known || !thrown.Known() || thrown.IsDefined() { return nil,thrown,known }

    // implicit Scalaz FutureInstances1.futureInstance(executor)
    if w.scalazModule==nil || !w.scalazModule() { return nil,no,false }
    instance,known:=newSourceBackendFutureInstance(executor,w)
    if !known { return nil,no,false }

    // Actual FutureInstance.map(fa)(f) = fa.map(f)(retained ec).
    // A completed failed fa retains its original erased Future identity.
    mapped,thrown,known:=sourceDefaultPromiseMap(future,func(value any)(any,sourceoption.Option[any],bool) {
        e,ok:=value.(sourceBackendEither)
        if !ok { return nil,no,false }
        d,known:=sourceBackendFromEither(e,w.disjunction)
        if !known { return nil,no,false }
        return d,sourceoption.None[any](),true
    },instance.ec,w.maps)
    if !known || !thrown.Known() || thrown.IsDefined() { return nil,thrown,known }
    result:=&sourceBackendEitherT[*sourceDefaultPromise]{run:mapped}; result.self=result
    return result,sourceoption.None[any](),true
}
