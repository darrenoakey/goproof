// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:211–236, 267–295. Dormant named launch of the
// actual source future. No public verifier selects this.
package gobra

import (
    "gobra-direct/backend"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    infocontext "gobra-direct/frontend/info/context"
    "gobra-direct/reporting"
    "gobra-direct/util"
    "gobra-direct/viper/server/core"
)

// The package owner retains the actual verification result and launch
// reservation together. It must keep root outstanding while constructing
// its source success-accounting Future and actual finite timeout waiter.
// It releases root once at its real waiting/launch scope exit, NOT on
// promise completion, not by a timer, and never as a substitute for an
// inner Viper stop/stream terminal receipt or source TaskFinished.
// The separate selected package accounting method maps the actual
// result after its source producer/terminal gate and waits on its Unit
// future; the eventual outer exception/timeout branches remain unbound.
type scopedVerificationRootLaunch struct{
    request *infocontext.ScopedCheckSourcesRequest
    root *info.ScopedRequestJoin
    verification *util.Future[reporting.VerifierResult]
    backendTerminal *backend.ScopedBackendTerminalTracker
    trace *scopedSourcePipelineTrace
    taskConfig frontend.Config // actual original outer package Config copy, not merged
    pkgID string
    collector *reporting.StatsCollector
    // Exact actual default context and its embedded fixed native
    // context at launch; unknown implementations remain nil.
    nativeExecutor *util.DefaultGobraExecutionContext
    nativeCore *core.DefaultVerificationExecutionContext
    // Written only by the actual outer owner once, then immutable.
    accountingStarted bool
    accountingFuture *util.Future[struct{}] // actual mapped Unit, not raw verification
    // True around only the actual synchronous in-file merge invocation.
    configMergeEntered bool
    configMergeReturned bool
    terminalProved chan struct{}
    taskFinishedReported chan struct{}
}

// Only this exact concrete default delegate has the source-audited
// Execute implementation (verification_execution_context.go108;
// concurrent.go242). It never waits on the submitted body, in contrast
// to the open GobraExecutionContext interface. Reject a missing or
// replaced embedded context, not merely a matching executor name.
func (l *scopedVerificationRootLaunch) matchesNativeDefaultExecutor()bool{
    return l!=nil&&l.nativeExecutor!=nil&&l.nativeCore!=nil&&
        l.nativeCore.ScopedSourceNativeOwnerBound()&&l.nativeExecutor.DefaultVerificationExecutionContext==l.nativeCore
}

// Actual package owner binds source policy only on the merged Config
// Right continuation, never from pre-merge flags. The root is
// acquired before getAndMergeInFileConfig and all actual continuations,
// and only a successfully returned launch transfers that ownership.
// A synchronous launch panic releases only its own entry reservation;
// any real child already admitted remains independently outstanding.
func (g *Gobra) beginScopedSourceVerification(pkgInfo *frontend.PackageInfo,config frontend.Config,
    executor util.GobraExecutionContext,retained *scopedPackageOwnerObservation,exitOwner *frontend.ScopedCLIExitOwner,
) *scopedVerificationRootLaunch{
    if retained==nil||retained.launch!=nil||exitOwner==nil{util.Violation("scoped launch requires its own unused package slot")}
    nativeExecutor,_:=executor.(*util.DefaultGobraExecutionContext)
    var nativeCore *core.DefaultVerificationExecutionContext
    if nativeExecutor!=nil{nativeCore=nativeExecutor.DefaultVerificationExecutionContext}
    // The exact partial launch is visible to the enclosing owner's
    // catch before any request or producer acquisition can unwind.
    launch:=&scopedVerificationRootLaunch{taskConfig:config,
        nativeExecutor:nativeExecutor,nativeCore:nativeCore}
    retained.launch=launch
    request:=infocontext.NewScopedSourcePipelineRequest()
    launch.request=request
    root:=request.BeginGobraVerificationProducerRoot()
    launch.root=root
    transferred:=false
    defer func(){if !transferred{root.Release()}}()
    request.BindPackageRootStats(config,pkgInfo)
    // The actual nested config-through-merge pipeline root is released
    // only as this synchronous launch returns/unwinds. The enclosing
    // package root remains outstanding for its separate accounting/wait.
    pipeline:=request.BeginGobraPipelineProducerRoot()
    defer pipeline.Release()
    reserve:=request.ReserveGobraPipelineProducer
    terminal:=new(backend.ScopedBackendTerminalTracker)
    launch.backendTerminal=terminal
    trace:=new(scopedSourcePipelineTrace)
    launch.trace=trace
    trace.enter(scopedSourceConfig)
    inputs:=config.RequireScopedSourcePackageInputs(pkgInfo)
    launch.configMergeEntered=true
    mergedConfig:=g.mergeInFileSourceInputs(config,inputs,exitOwner)
    launch.configMergeReturned=true
    result:=scopedPipelineFlatMap(executor,mergedConfig,trace,scopedSourceConfig,
        func(finalConfig frontend.Config)reporting.IntermediateVerifierResult[reporting.VerifierResult]{
            trace.bindMergedSourceConfig(finalConfig)
            if !request.Evidence().BindSourcePipelineConfig(info.ScopedSourcePipelineConfig{
                Parse:finalConfig.ShouldParse,Check:finalConfig.ShouldTypeCheck,Desugar:finalConfig.ShouldDesugar,
                Encode:finalConfig.ShouldViperEncode,Verify:finalConfig.ShouldVerify,
            }){util.Violation("scoped source request requires its merged Config policy")}
            return g.performScopedParsingThroughVerification(finalConfig,pkgInfo,executor,request,terminal,trace)
        },reserve)
    future:=mergeScopedSourcePipeline(executor,result,trace,reserve)
    launch.verification=future
    launch.pkgID=pkgInfo.ID()
    launch.collector=config.Reporter.(*reporting.StatsCollector)
    transferred=true
    return launch
}

// A source accepted exit during synchronous in-file config has
// already unwound both actual launch reservations. Its retained root
// Stats token was bound, but there has been no Check/report holder,
// cancellation, TaskFinished or Seal. The shutdown hook remains the
// original source hook. These observations neither retire nor wait.
func (l *scopedVerificationRootLaunch) sourceConfigExitClosed()bool{
    if l==nil||l.request==nil||l.root==nil||l.trace==nil||l.backendTerminal==nil||
        !l.configMergeEntered||l.configMergeReturned||l.verification!=nil||
        l.accountingStarted||l.terminalProved!=nil||l.taskFinishedReported!=nil||
        l.backendTerminal.SourceBackendEntered(){return false}
    l.trace.mu.Lock()
    onlyConfig:=!l.trace.merged&&l.trace.configPolicy==nil&&l.trace.steps[scopedSourceConfig].state==scopedSourceStepEntered
    for i:=scopedSourceParse;i<scopedSourcePipelineSteps;i++{
        if l.trace.steps[i].state!=scopedSourceStepNotEntered{onlyConfig=false}
    }
    l.trace.mu.Unlock()
    if !onlyConfig{return false}
    pipeline,known:=l.request.GobraPipelineProducersDone()
    if !known{return false}
    select{case <-pipeline:default:return false}
    outer,known:=l.request.GobraVerificationProducersDone()
    if !known{return false}
    select{case <-outer:default:return false}
    if _,begun:=l.request.TypeCheckProducersDone();begun{return false}
    e:=l.request.Evidence().ObserveSourcePhases()
    return e.Begun==0&&e.Finished==0&&e.Pending==0&&!e.Interrupted&&!e.Sealed&&e.IssueCount==0&&
        e.SourceTypeCheckDemand==0&&e.SourceTypeCheckStarted==0&&e.SourceReportDemand==0&&e.SourceReportStarted==0
}
