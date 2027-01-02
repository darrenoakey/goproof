// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:96–125. Actual selected package result map
// and its Unit Future timeout; dormant terminal safety gate.
package gobra

import (
    "sync"
    "gobra-direct/backend"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

type scopedPackageTerminalUnavailable struct{stage string}
func (e scopedPackageTerminalUnavailable) Error()string{
    return "scoped package terminal unavailable: "+e.stage
}

// A closed gate certifies only the actual source producer and backend
// terminal prerequisites observed here; it is not a result admission,
// task-finished report or request Seal. The selected package owner is
// still responsible for its actual exception/timeout branches and joins.
func (l *scopedVerificationRootLaunch) sourceTerminalProved()bool{
    if l==nil||l.terminalProved==nil{return false}
    select{case <-l.terminalProved:return true;default:return false}
}
func (l *scopedVerificationRootLaunch) sourceTaskFinishedReported()bool{
    if l==nil||l.taskFinishedReported==nil{return false}
    select{case <-l.taskFinishedReported:return true;default:return false}
}

// This is a safety prerequisite to the original result mapper, not
// a new result producer: forward the actual raw Future value only after
// the real config-through-merge pipeline and any begun Check producers
// join. Never wait all Gobra producers here: that set includes this
// actual gate, result mapper and timeout waiter. Never block an executor
// callback while waiting for other actual source work on that executor.
func (l *scopedVerificationRootLaunch) terminalGatedSourceResult()*util.Future[reporting.VerifierResult]{
    out:=util.NewFuture[reporting.VerifierResult]()
    reserve:=l.request.ReserveGobraVerificationProducer
    util.StartJoinedTaskProducer(reserve,func(){
        value:=awaitReady(l.verification)
        unavailable:=func(stage string){
            out.Complete(util.FutureValue[reporting.VerifierResult]{Failure:scopedPackageTerminalUnavailable{stage}})
        }
        pipeline,begun:=l.request.GobraPipelineProducersDone()
        if !begun{unavailable("actual pipeline producer ownership");return}
        <-pipeline
        // Source Check can only be launched by an actual pipeline
        // continuation. Its root's absence is now known, not inferred
        // from a missing result or from a timeout.
        if check,begun:=l.request.TypeCheckProducersDone();begun{<-check}
        if l.backendTerminal.SourceBackendEntered(){
            switch l.backendTerminal.TerminalStatus(){
            case backend.ScopedBackendNativeTerminal,backend.ScopedBackendNoDispatch:
                // Actual direct native worker/child terminal or actual
                // source no-dispatch selection. No server-stream claim.
            default:
                unavailable("actual backend inner/stream terminal")
                return
            }
        }
        // A never-entered backend dispatcher is proof of no backend work
        // only because every actual upstream pipeline producer is joined.
        close(l.terminalProved)
        out.Complete(value)
    })
    return out
}

// Actual package owner invokes this once with the original outer suite
// accounting state and executor, while retaining its own launch lease.
// The selected source TaskFinished event is the first effect of the
// success mapper, after genuine terminal proof. An unresolved receipt
// fails the gate technically without running the mapper. A source
// exception still bypasses Future.map and belongs to the later actual
// package owner's exception branch.
func (l *scopedVerificationRootLaunch) mapAndAwaitPackageResult(executor util.GobraExecutionContext,
    name string,isVerifyingMultiplePackages bool,mu *sync.Mutex,warningCount *int,allVerifierErrors *[]reporting.VerifierError,
)(util.FutureValue[struct{}],bool){
    if l==nil||l.root==nil||l.request==nil||l.verification==nil||l.backendTerminal==nil||
        l.collector==nil||l.accountingStarted||mu==nil||warningCount==nil||allVerifierErrors==nil{
        util.Violation("scoped package result accounting requires its actual launch and suite owner")
    }
    l.accountingStarted=true
    l.terminalProved=make(chan struct{})
    l.taskFinishedReported=make(chan struct{})
    reserve:=l.request.ReserveGobraVerificationProducer
    gated:=l.terminalGatedSourceResult()
    future:=mapFutureWithProducerJoin(executor,gated,func(result reporting.VerifierResult)struct{}{
        // The actual request-owned source task event; never a name-only
        // ordinary holder retirement. Report returns before accounting.
        l.collector.Report(l.request.ScopedTaskFinishedMessage())
        close(l.taskFinishedReported)
        accountFinishedPackageResult(result,l.collector,l.pkgID,l.taskConfig,name,
            isVerifyingMultiplePackages,mu,warningCount,allVerifierErrors)
        return struct{}{}
    },reserve)
    // Original timeout is the OUTER package config, not a rewritten
    // in-file timeout or a wait on the raw verification result. The
    // existing finite native waiter keeps its own actual producer join.
    // No root release, exception/timeout TaskFinished, or Seal here.
    l.accountingFuture=future
    return awaitResultWithProducerJoin(future,l.taskConfig.PackageTimeout,reserve)
}
