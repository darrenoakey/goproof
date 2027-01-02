// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Gobra Gobra.scala:129-137 and Silicon Exceptions.scala27.
// Actual selected source NonFatal failure identity. No solver logic,
// failure reconstruction, arbitrary panic classification or fallback.
package gobra

import (
    "gobra-direct/backend"
    "gobra-direct/viper/silicon"
)

// Original Gobra explicitly names ProverInteractionFailed as a
// nonfatal package exception. Admit only that concrete reporting
// RuntimeException from the same actual final Verify/merge/raw/mapped
// Future and Await, after real backend native terminal proof. Native
// technical refusals or wrappers are not guessed as this source class.
func (l *scopedVerificationRootLaunch) sourceKnownBackendException(failure any)bool{
    expected,ok:=failure.(*silicon.ProverInteractionFailed)
    if !ok||!expected.ScopedSourceReportingExceptionBound()||
        expected.RuntimeException.Name!="viper.silicon.reporting.ProverInteractionFailed"||
        expected.RuntimeException.Msg!=expected.Message()||expected.RuntimeException.Cause!=nil{return false}
    if l==nil||!l.sourceTerminalProved()||l.backendTerminal==nil||
        l.backendTerminal.TerminalStatus()!=backend.ScopedBackendNativeTerminal||
        l.trace==nil||l.verification==nil||l.accountingFuture==nil||
        l.sourceTaskFinishedReported(){return false}
    actual,merge,known:=l.trace.sourceVerifyFutureFailures()
    if !known{return false}
    check:=func(value any)bool{
        concrete,ok:=value.(*silicon.ProverInteractionFailed)
        return ok&&concrete==expected
    }
    if !check(actual)||!check(merge){return false}
    raw,done:=l.verification.Value()
    if !done||!check(raw.Failure){return false}
    mapped,done:=l.accountingFuture.Value()
    return done&&check(mapped.Failure)
}

// Actual original catch branch reported and accounted the observed
// exception, then returned through stats write and launch root exit.
// Retain the exact actual outer producer channel; its consumer
// separately chooses an already-closed observation or qualified join.
func (p scopedPackageOwnerObservation) sourceExceptionMappedOwner()(<-chan struct{},bool){
    if p.timedOut||!p.sourceExceptionReturned||!p.ownerReturned||p.unavailable!=nil||
        p.launch==nil||p.launch.request==nil||p.outerDone==nil{return nil,false}
    outer,known:=p.launch.request.GobraVerificationProducersDone()
    if !known||outer!=p.outerDone||!p.launch.sourceKnownBackendException(p.waited.Failure){return nil,false}
    return outer,true
}
func (p scopedPackageOwnerObservation) sourceExceptionMappedClosed()bool{
    outer,known:=p.sourceExceptionMappedOwner()
    if !known{return false}
    select{case <-outer:return true;default:return false}
}

// Actual failed mapped Unit delivered to Await, original exception
// catch/report/account/stats returned, and raw pipeline/Check/native
// terminal already proved. Failure bypassed the result mapper, so
// any remaining reservation belongs only to the actual outer gate,
// transform/transfer completion and finite waiter tails. As with a
// successful mapped Unit, wait on an open tree only with the exact
// default native executor captured at launch. A custom Execute may
// block after publishing a value; do not join that unknown.
// This is ordinary suite post-foreach only; immediate source exit
// still uses the nonblocking sourceExceptionMappedClosed predicate.
func (p scopedPackageOwnerObservation) joinSourceExceptionMapped()bool{
    outer,known:=p.sourceExceptionMappedOwner()
    if !known{return false}
    select{case <-outer:return true;default:}
    if !p.launch.matchesNativeDefaultExecutor(){return false}
    <-outer
    return true
}
