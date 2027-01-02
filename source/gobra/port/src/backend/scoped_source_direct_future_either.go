// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cce backend/Silicon.scala fbf658e5.
// Scala 2.13.18 Future.scala 2701ee46, Either.scala 0542decb.
// Scalaz 7.3.7 EitherT.scala b32475f5, Either.scala 343bcec6,
// std/Future.scala 3edae049. This is the selected typed composition,
// not an implementation of the physical Future transformation executor.
package backend

import (
    "gobra-direct/reporting"
    "gobra-direct/viper/deps/sourceoption"
    vpr "gobra-direct/viper/silver"
)

// Selected Scala immutable nominal Either case classes. Only the concrete
// two case constructor and fold routes used by the original are admitted.
type sourceBackendEither interface{ sourceBackendEither() }
type sourceBackendLeft struct { self *sourceBackendLeft; value reporting.NegativeVerifierResult }
type sourceBackendRight struct { self *sourceBackendRight; value vpr.VerificationResult }
func (*sourceBackendLeft) sourceBackendEither() {}
func (*sourceBackendRight) sourceBackendEither() {}
func newSourceBackendLeft(value reporting.NegativeVerifierResult) *sourceBackendLeft {
    v:=&sourceBackendLeft{value:value}; v.self=v; return v
}
func newSourceBackendRight(value vpr.VerificationResult) *sourceBackendRight {
    v:=&sourceBackendRight{value:value}; v.self=v; return v
}

// Scalaz -\/ and \/- are distinct case-class values, not Scala Either
// relabeled or an ordinary Gobra util.Either.
type sourceBackendDisjunction interface{ sourceBackendDisjunction() }
type sourceBackendDisjunctionLeft struct { self *sourceBackendDisjunctionLeft; a reporting.NegativeVerifierResult }
type sourceBackendDisjunctionRight struct { self *sourceBackendDisjunctionRight; b vpr.VerificationResult }
func (*sourceBackendDisjunctionLeft) sourceBackendDisjunction() {}
func (*sourceBackendDisjunctionRight) sourceBackendDisjunction() {}

// Original Either.fold admits precisely a known Right or Left. Both
// function arguments have already been evaluated before this match.
func sourceBackendEitherFold(e sourceBackendEither,fa func(reporting.NegativeVerifierResult)(sourceBackendDisjunction,bool),fb func(vpr.VerificationResult)(sourceBackendDisjunction,bool)) (sourceBackendDisjunction,bool) {
    switch v:=e.(type) {
    case *sourceBackendRight:
        if v==nil || v.self!=v || fb==nil { return nil,false }
        return fb(v.value)
    case *sourceBackendLeft:
        if v==nil || v.self!=v || fa==nil { return nil,false }
        return fa(v.value)
    default:
        return nil,false
    }
}

type sourceBackendDisjunctionEffects struct {
    companion func()bool
    leftCaseCompanion func()bool
    rightCaseCompanion func()bool
}

func sourceBackendFromEither(e sourceBackendEither,w *sourceBackendDisjunctionEffects) (sourceBackendDisjunction,bool) {
    if w==nil || w.companion==nil || !w.companion() { return nil,false }
    // \/.left[A,B], then \/.right[A,B]; case construction belongs in
    // the selected function body, not while either function is obtained.
    fa:=func(a reporting.NegativeVerifierResult)(sourceBackendDisjunction,bool) {
        if w.leftCaseCompanion==nil || !w.leftCaseCompanion() { return nil,false }
        v:=&sourceBackendDisjunctionLeft{a:a}; v.self=v; return v,true
    }
    if !w.companion() { return nil,false }
    fb:=func(b vpr.VerificationResult)(sourceBackendDisjunction,bool) {
        if w.rightCaseCompanion==nil || !w.rightCaseCompanion() { return nil,false }
        v:=&sourceBackendDisjunctionRight{b:b}; v.self=v; return v,true
    }
    return sourceBackendEitherFold(e,fa,fb)
}

// U,E,D are actual Future[Unit], Future[Either], Future[\/]
// source-owner representations. X is the actual Gobra execution context
// and F is the actual Scalaz FutureInstance. None is an ordinary native
// Future or a newly manufactured completed future. The retained concrete
// transformation/Try/execution providers remain a mandatory dependency.
type sourceBackendFutureEffects[X,U,E,D,F any] struct {
    eitherTCompanion func()bool
    futureCompanion func()bool
    unit func()(U,bool)
    // Actual Future.map/transform with its selected by-name body.
    unitMap func(U,func()(sourceDirectGobraSiliconBodyOutcome[sourceBackendEither],bool),X)(E,bool)
    scalazCompanion func()bool
    futureInstanceClass func()bool
    futureInstance func(X)(F,bool)
    // Actual FutureInstance's retained execution context, forwarded
    // through its map implementation to the Future.map lower.
    futureInstanceContext func(F)(X,bool)
    eitherMap func(E,func(sourceBackendEither)(sourceBackendDisjunction,bool),X)(D,bool)
    disjunction *sourceBackendDisjunctionEffects
}

type sourceBackendEitherT[D any] struct {
    self *sourceBackendEitherT[D]
    run D
}
func (v *sourceBackendEitherT[D]) sourceRun()(D,bool) {
    var zero D
    if v==nil || v.self!=v { return zero,false }
    return v.run,true
}

// Future.apply(body) = unit.map(_ => body), then independently obtain
// Scalaz's implicit FutureInstance for the same executor and execute
// EitherT.fromEither = apply(F.map(e)(_.fold(\/.left, \/.right))).
// Actual Future failure propagation and callback scheduling are the
// concrete transformation owner's responsibility, never fabricated here.
func sourceDirectGobraSiliconVerifyFuture[X,U,E,D,F any](s *Silicon,rep vpr.Reporter,program *vpr.Program,executor X,
    body sourceDirectGobraSiliconBodyEffects[sourceBackendEither],w *sourceBackendFutureEffects[X,U,E,D,F]) (*sourceBackendEitherT[D],bool) {
    if s==nil || s.sourceDirect==nil || s.sourceDirect.self!=s || w==nil || w.eitherTCompanion==nil || !w.eitherTCompanion() { return nil,false }
    if w.futureCompanion==nil || !w.futureCompanion() || w.unit==nil { return nil,false }
    unit,known:=w.unit()
    if !known || w.unitMap==nil || body.right!=nil { return nil,false }
    body.right=func(value vpr.VerificationResult)(sourceBackendEither,bool) { return newSourceBackendRight(value),true }
    future,known:=w.unitMap(unit,func()(sourceDirectGobraSiliconBodyOutcome[sourceBackendEither],bool) {
        return sourceDirectGobraSiliconFutureBody(s,rep,program,&body)
    },executor)
    if !known || w.scalazCompanion==nil || !w.scalazCompanion() || w.futureInstanceClass==nil || !w.futureInstanceClass() || w.futureInstance==nil { return nil,false }
    instance,known:=w.futureInstance(executor)
    if !known || w.futureInstanceContext==nil { return nil,false }
    context,known:=w.futureInstanceContext(instance)
    if !known || w.eitherMap==nil { return nil,false }
    mapped,known:=w.eitherMap(future,func(v sourceBackendEither)(sourceBackendDisjunction,bool) { return sourceBackendFromEither(v,w.disjunction) },context)
    if !known { return nil,false }
    // EitherT.apply takes the actual mapped Future as its run val.
    result:=&sourceBackendEitherT[D]{run:mapped}; result.self=result
    return result,true
}

// The physical transform receives either the exact normal value or the
// actual represented thrown reference. A technical unknown does not
// construct a Scala Failure and cannot complete the source future.
func sourceBackendFutureBodyValue(outcome sourceDirectGobraSiliconBodyOutcome[sourceBackendEither]) (sourceBackendEither,sourceoption.Option[any],bool) {
    if !outcome.thrown.Known() { return nil,sourceoption.Option[any]{},false }
    if outcome.thrown.IsDefined() {
        if outcome.value!=nil { return nil,sourceoption.Option[any]{},false }
        return nil,outcome.thrown,true
    }
    switch v:=outcome.value.(type) {
    case *sourceBackendRight:
        if v==nil || v.self!=v { return nil,sourceoption.Option[any]{},false }
    case *sourceBackendLeft:
        if v==nil || v.self!=v { return nil,sourceoption.Option[any]{},false }
    default:
        return nil,sourceoption.Option[any]{},false
    }
    return outcome.value,outcome.thrown,true
}
