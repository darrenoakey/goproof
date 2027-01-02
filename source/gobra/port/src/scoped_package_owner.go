// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:94–140. Actual dormant one-package owner.
// No public suite/verification selects this yet.
package gobra

import (
    "fmt"
    "log/slog"
    "sync"
    "time"
    "gobra-direct/frontend"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

// Actual source package wait observation. An unresolved path retains the
// real launch and its root; the caller may not convert it into a semantic
// result, force task-finished, or Seal. A supplied outerDone channel
// belongs to the real producer tree AFTER this owner's root release;
// it can still be open (e.g. a real late timeout waiter/mapper).
// Neither its presence nor its close is a public admission verdict.
type scopedPackageOwnerObservation struct{
    launch *scopedVerificationRootLaunch
    waited util.FutureValue[struct{}]
    timedOut bool
    timeoutReportReturned bool // actual timeout branch TaskFinished returned
    sourceExceptionReturned bool // actual qualified NonFatal report/account returned
    unavailable error
    outerDone <-chan struct{}
    // Set only after this actual normal branch releases its own root.
    ownerReturned bool
    sealReady bool // set only by this suite after its actual successful one-shot Seal
}

// Original suite supplies its actual config, concrete collector and
// accounting variables. The actual merged source Config governs the
// package policy; this method does not expose a public result.
// A synchronous launch panic remains outside package exception accounting,
// exactly as the original verification call before Await.result.
func (g *Gobra) runScopedPackageOwner(pkgInfo *frontend.PackageInfo,config frontend.Config,
    statsCollector *reporting.StatsCollector,executor util.GobraExecutionContext,name string,
    isVerifyingMultiplePackages bool,mu *sync.Mutex,warningCount *int,allVerifierErrors *[]reporting.VerifierError,
    allTimeoutErrors *[]*reporting.TimeoutError,allExceptionErrors *[]*reporting.ExceptionError,
    infrastructure *[]reporting.PackageInfrastructureIssue,result *scopedPackageOwnerObservation,exitOwner *frontend.ScopedCLIExitOwner,
){
    if result==nil||result.launch!=nil||result.ownerReturned||exitOwner==nil||pkgInfo==nil||statsCollector==nil||mu==nil||warningCount==nil||allVerifierErrors==nil||
        allTimeoutErrors==nil||allExceptionErrors==nil||infrastructure==nil{
        util.Violation("scoped package owner requires its actual suite accounting")
    }
    pkgID:=pkgInfo.ID()
    slog.Info(fmt.Sprintf("Verifying package %s [%s]",pkgID,time.Now().Format("15:04:05")))
    taskConfig:=config
    taskConfig.Reporter=statsCollector
    taskConfig.TaskName=pkgID
    launch:=g.beginScopedSourceVerification(pkgInfo,taskConfig,executor,result,exitOwner)
    releaseRoot:=false
    // Only after actual terminal and TaskFinished report, source branch
    // accounting and report body return may the owner release its own
    // entry reservation, at its actual scope exit. Any still-running
    // mapper/waiter remains independently reserved in the outer tree.
    defer func(){
        if releaseRoot{
            launch.root.Release()
            result.ownerReturned=true
        }
    }()
    value,timedOut:=launch.mapAndAwaitPackageResult(executor,name,isVerifyingMultiplePackages,mu,warningCount,allVerifierErrors)
    result.waited=value
    result.timedOut=timedOut
    switch{
    case timedOut:
        slog.Error(fmt.Sprintf("The verification of package %s timed out after %s.",pkgID,config.PackageTimeout))
        if !launch.sourceTerminalProved(){
            // Original timeout is observed, but unresolved inner work
            // cannot authorize retirement or a semantic timeout accounting.
            result.unavailable=scopedPackageTerminalUnavailable{"package timeout before actual terminal"}
            return
        }
        // Actual terminal independently established, even though the
        // source Unit mapper/waiter has exceeded the original timeout.
        // The original timeout branch reports TaskFinished; its scoped
        // holder token safely admits the original possible late duplicate.
        statsCollector.Report(launch.request.ScopedTaskFinishedMessage())
        result.timeoutReportReturned=true
        accountTimedOutPackage(statsCollector,pkgID,allTimeoutErrors)
    case value.Failure!=nil:
        logThrowable(fmt.Sprintf("The verification of package %s was aborted by an exception.",pkgID),value.Failure,nil)
        if !launch.sourceTerminalProved(){
            // Do not turn a failed terminal gate into ordinary source
            // exception accounting or remove any request holder.
            result.unavailable=scopedPackageTerminalUnavailable{"package exception before actual terminal"}
            return
        }
        knownSourceException:=launch.sourceKnownBackendException(value.Failure)
        statsCollector.Report(launch.request.ScopedTaskFinishedMessage())
        if unknown,technical:=value.Failure.(*reporting.ScopedSourceCausedByUnavailable);technical{
            *infrastructure=append(*infrastructure,reporting.PackageInfrastructureIssue{PackageID:pkgID,Cause:unknown})
        }else{
            accountFailedPackage(pkgID,value.Failure,infrastructure,allExceptionErrors)
            result.sourceExceptionReturned=knownSourceException
        }
    default:
        // Successful mapped Unit means its actual source TaskFinished
        // callback returned; require its separate retained receipt.
        if !launch.sourceTerminalProved()||!launch.sourceTaskFinishedReported(){
            result.unavailable=scopedPackageTerminalUnavailable{"package result report receipt"}
            return
        }
    }
    // The original post-package stats write, after exactly the observed
    // and admitted source branch. Unknown receipt paths above do not
    // pretend their accounting or report write completed.
    writePackageStatsReport(config,statsCollector)
    outer,owned:=launch.request.GobraVerificationProducersDone()
    if !owned{
        result.unavailable=scopedPackageTerminalUnavailable{"actual outer producer owner"}
        return
    }
    result.outerDone=outer
    releaseRoot=true
    return
}
