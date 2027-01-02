// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Gobra.scala:65–183 (blob 63fb99e2aede37ab823918590ec893f10a00b9da).
// Actual selected source suite iteration and final summary consumer.
// No public verifier selects this yet.
package gobra

import (
    "log/slog"
    "os"
    "reflect"
    "runtime/debug"
    "sync"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/reporting"
    "gobra-direct/util"
    "gobra-direct/viper/server/core"
    "gobra-direct/viper/rt"
)

// A dormant CLI consumer of the actual selected source suite. Main
// still creates its executor/verifier and runs its original ordinary
// catch/finally path; nothing selects this consumer from Main. The
// future caller must supply that exact created verifier and executor,
// after the existing frontend binding. Keep a technical/unresolved
// return distinct from the original semantic result and preserve the
// actual suite/executor owner: code is not permission to terminate.
type scopedSourceRunnerCompletion uint8
const (
    scopedSourceRunnerNotCompleted scopedSourceRunnerCompletion=iota
    scopedSourceRunnerPreflightCompleted
    scopedSourceRunnerSuiteCompleted
)
type scopedSourceRunnerOutcome struct{
    verifier GoVerifier
    executor util.GobraExecutionContext
    // Native original Main creates a concrete default context. The
    // dormant selected finalizer admits only that same captured owner;
    // a custom implementation may be used for source suite results
    // but its termination is not the source default lifecycle.
    nativeExecutor *util.DefaultGobraExecutionContext
    nativeCore *core.DefaultVerificationExecutionContext
    suite *scopedSuiteOwnerObservation
    code int
    exitCodeKnown bool
    completed scopedSourceRunnerCompletion
    mainBodyReturned bool
    // True only during the actual bounded preflight invocation.
    preflightEntered bool
    preflightReturned bool
    preflightUnavailableConfig *frontend.Config // actual native backend gate input
    finalizationStarted bool
    finalizationUnavailable error
    unavailable error
    panicFailure any // original caught Throwable/Exception, never a semantic result
    cliExitOwner *frontend.ScopedCLIExitOwner
    exitRequest *frontend.CLIExit // immediate CLI exit, distinct from normal finally result
}

// Dormant selected Main owner, corresponding to Gobra.scala411–474
// and the existing Main's exact creation/setup order. The caller's
// private slot owns the actual observation BEFORE any setup/creation;
// a synchronous panic cannot discard the executor or any later
// package root already retained there. As in the original Main,
// creation is outside the catch. The original Main remains unchanged.
// The original caught failure remains an unresolved owner. The named
// finally below is selected only on an actual normal-completed source
// preflight/suite with the exact native default context and all
// admitted owners; no immediate exit or panic selects it.
func (r *GobraRunner) runScopedSourceMain(args []string,retained **scopedSourceRunnerOutcome){
    if retained==nil||*retained!=nil{util.Violation("scoped Main requires its own unused retained owner slot")}
    out:=&scopedSourceRunnerOutcome{cliExitOwner:new(frontend.ScopedCLIExitOwner)}
    *retained=out
    slog.SetDefault(slog.New(&logbackHandler{out:os.Stdout,mu:&sync.Mutex{}}))
    r.bindScopedSourceFrontend()
    // Actual original Main creates a fresh default execution context,
    // before createVerifier and outside its catch. Do not use the
    // ordinary GoRunner's injectable factory, which could return a
    // genuine but preexisting context owned by somebody else.
    native:=core.NewDefaultVerificationExecutionContext("Actor_System","thread",rt.None[int]())
    wrapper:=&util.DefaultGobraExecutionContext{DefaultVerificationExecutionContext:native}
    out.executor=wrapper
    out.nativeExecutor=wrapper
    out.nativeCore=native
    out.verifier=r.CreateVerifier()
    defer func(){
        if failure:=recover();failure!=nil{
            if exit,owned:=out.cliExitOwner.AcceptedSignal(failure);owned{
                // The original immediate exit is not a Throwable
                // diagnostic or a normal result/finally code. A
                // package-owned request may still retain producers.
                out.exitRequest=&exit
                out.code=exit.Code
                out.exitCodeKnown=false
                if out.immediateSourcePreflightExitReady()||out.immediateSourceConfigExitReady(){
                    // Original Scallop immediate process exit does not
                    // return to GobraRunner finally/terminate. The
                    // exact config exit also precedes its pipeline Future.
                    out.finalizationStarted=true
                    out.exitCodeKnown=true
                    Exit(exit.Code)
                    return
                }
                out.unavailable=scopedPackageTerminalUnavailable{"actual immediate CLI exit requires retained source owner resolution"}
                return
            }
            // Retain the actual thrown value even if reporting itself
            // unwinds. Keep the source catch's diagnostic exit code,
            // not permission for the future finally/Exit consumer.
            out.panicFailure=failure
            out.exitCodeKnown=false
            out.unavailable=scopedPackageTerminalUnavailable{"source Main panic with retained owner"}
            reportFailure(out.verifier,failure,debug.Stack())
            out.code=1
            // The sole admitted actual preflight exception is the
            // marked source Int overflow. Report returned, so source
            // catch assigned exitCode=1 before normal finally.
            if out.caughtSourcePreflightFinallyReady(){
                out.unavailable=nil
                out.exitCodeKnown=true
                out.finalizationStarted=true
                terminate(out.executor)
                Exit(out.code)
            }
            return
        }
        // A nil recover (e.g. Goexit) is not proof of source return.
        if out.mainBodyReturned&&out.exitCodeKnown{out.finalizeNormalSourceMain()}
    }()
    r.runScopedSource(out,args)
    out.mainBodyReturned=true
}

// Exact Main-created concrete verifier/default executor. The
// underlying native context's original constructor and defaults
// are retained; an arbitrary caller-created zero/copied struct
// cannot stand in for source Main or authorize its process exit.
func(o *scopedSourceRunnerOutcome) sourceMainDefaultOwnerBound()bool{
    if o==nil||o.nativeExecutor==nil||o.nativeCore==nil||
        o.nativeExecutor.DefaultVerificationExecutionContext!=o.nativeCore||
        !o.nativeCore.ScopedSourceDefaultMainOwnerBound(){return false}
    current,known:=o.executor.(*util.DefaultGobraExecutionContext)
    if !known||current!=o.nativeExecutor{return false}
    verifier,known:=o.verifier.(*Gobra)
    return known&&verifier!=nil
}

// Actual originally accepted immediate CLI request while Config
// preflight had not returned. The suite call/registration/producer
// launch cannot yet have occurred. A request from in-file config
// after a suite launch is NOT this boundary and remains unresolved.
// Never synthesize an exit code from a panic or package observation.
func (o *scopedSourceRunnerOutcome) immediateSourcePreflightExitReady()bool{
    if o==nil||o.exitRequest==nil||o.cliExitOwner==nil||!o.preflightEntered||o.preflightReturned||
        o.suite!=nil||o.mainBodyReturned||o.completed!=scopedSourceRunnerNotCompleted||
        o.exitCodeKnown||o.finalizationStarted||o.finalizationUnavailable!=nil||o.unavailable!=nil||o.panicFailure!=nil{return false}
    // Source Scallop help/version and option error are only 0/1.
    return o.sourceMainDefaultOwnerBound()&&o.code==o.exitRequest.Code&&(o.code==0||o.code==1)
}

// Actual in-file configuration parsing can issue the same Scallop
// immediate process exit synchronously, before verify returns the
// Future or the package owner installs its result mapper. No source
// TaskFinished or Seal occurs on that branch. All earlier selected
// packages must already have independently retired and joined;
// preserve a genuine unresolved earlier timeout rather than forcing
// shutdown, waiting after exit, or manufacturing a terminal receipt.
func (o *scopedSourceRunnerOutcome) immediateSourceConfigExitReady()bool{
    if o==nil||o.exitRequest==nil||o.cliExitOwner==nil||!o.preflightEntered||!o.preflightReturned||
        o.suite==nil||o.mainBodyReturned||o.completed!=scopedSourceRunnerNotCompleted||
        o.exitCodeKnown||o.finalizationStarted||o.finalizationUnavailable!=nil||o.unavailable!=nil||o.panicFailure!=nil||
        o.code!=o.exitRequest.Code||(o.code!=0&&o.code!=1){return false}
    if !o.sourceMainDefaultOwnerBound(){return false}
    suite:=o.suite
    if suite.iterationCompleted||suite.summary!=nil||suite.collector==nil||len(suite.packages)==0{return false}
    // Earlier real package owners returned normally. Check their
    // existing closed producer/report/phase evidence without waiting
    // or inventing a Seal that original foreach never reached.
    for i:=0;i<len(suite.packages)-1;i++{
        p:=suite.packages[i]
        if p.sealReady{return false}
        if _,known:=p.sourcePhaseObservation();!known{return false}
    }
    current:=suite.packages[len(suite.packages)-1]
    if current.ownerReturned||current.unavailable!=nil||current.outerDone!=nil||current.sealReady||
        current.timedOut||current.waited.Failure!=nil||current.launch==nil{return false}
    l:=current.launch
    collector,known:=l.taskConfig.Reporter.(*reporting.StatsCollector)
    if !known||collector!=suite.collector{return false}
    return l.sourceConfigExitClosed()
}

// Original GobraRunner catch(Exception) -> exitCode=1 -> finally
// terminate then Exit. Admit only an exact source exception origin,
// never all native LogicException/error values (technical guards use
// those too). No suite/root launched during this actual preflight.
func (o *scopedSourceRunnerOutcome) caughtSourcePreflightFinallyReady()bool{
    if o==nil||o.panicFailure==nil||o.exitRequest!=nil||o.cliExitOwner==nil||
        !o.preflightEntered||o.preflightReturned||o.suite!=nil||o.mainBodyReturned||
        o.completed!=scopedSourceRunnerNotCompleted||o.exitCodeKnown||o.code!=1||
        o.finalizationStarted||o.finalizationUnavailable!=nil{return false}
    failure,known:=o.panicFailure.(*frontend.CLIException)
    if !known||!failure.ScopedSourceCutInputIntOverflow(){return false}
    return o.sourceMainDefaultOwnerBound()
}

// Validate only the actual normal source Main completion, not just
// the integer code or a closed result Future. The preflight branch
// never launched a suite. The suite branch has its actual final
// summary and an independent successful Seal receipt per package.
func (o *scopedSourceRunnerOutcome) normalSourceFinallyReady()bool{
    if o==nil||!o.mainBodyReturned||!o.exitCodeKnown||o.finalizationStarted||o.finalizationUnavailable!=nil||o.unavailable!=nil||
        o.panicFailure!=nil||o.exitRequest!=nil||o.cliExitOwner==nil{return false}
    if !o.sourceMainDefaultOwnerBound()||o.code<0||o.code>1{return false}
    switch o.completed{
    case scopedSourceRunnerPreflightCompleted:return o.suite==nil
    case scopedSourceRunnerSuiteCompleted:
        return o.suite!=nil&&o.suite.summary!=nil&&o.suite.sourceSealsObserved()&&
            o.code==runnerResultExitCode(o.suite.summary)
    default:return false
    }
}

// Gobra.scala463–474: same original terminate then process Exit,
// including terminate's existing catch. One-shot before the first
// action; this is the actual selected normal finally, not a claim
// that termination joined additional unrelated runtime workers.
// Immediate CLI exit, caught panic and unresolved owners deliberately
// have no path here. The ordinary Main and signal Exit stay untouched.
func (o *scopedSourceRunnerOutcome) finalizeNormalSourceMain(){
    if !o.normalSourceFinallyReady(){
        if o!=nil&&!o.finalizationStarted&&o.finalizationUnavailable==nil{o.finalizationUnavailable=scopedPackageTerminalUnavailable{"actual normal source Main finalization"}}
        return
    }
    o.finalizationStarted=true
    terminate(o.executor)
    Exit(o.code)
}

// Native interface nil can carry a typed-nil implementation. Refuse
// only that invalid value (including a concrete default with missing
// embedded native context), without substituting or invoking a custom
// nonnil executor. The ordinary runner does not use this gate.
func sourceRunnerExecutorPresent(executor util.GobraExecutionContext)bool{
    if executor==nil{return false}
    v:=reflect.ValueOf(executor)
    switch v.Kind(){
    case reflect.Chan,reflect.Func,reflect.Interface,reflect.Map,reflect.Pointer,reflect.Slice:
        if v.IsNil(){return false}
    }
    if native,ok:=executor.(*util.DefaultGobraExecutionContext);ok{
        return native.DefaultVerificationExecutionContext!=nil&&native.DefaultVerificationExecutionContext.ScopedSourceNativeOwnerBound()
    }
    return true
}

// Gobra.scala411–443: invoke the same ordinary preflight and result
// classification, but select the exact source suite at the original
// verifyAllPackages callsite. No callback or fallback verifier. The
// existing source Main creation/catch/finally and Exit remain unchanged;
// this consumer neither recovers panics nor terminates an unknown owner.
func (r *GobraRunner) runScopedSource(out *scopedSourceRunnerOutcome,args []string){
    if out==nil||out.cliExitOwner==nil||out.exitRequest!=nil||out.suite!=nil||out.exitCodeKnown||out.unavailable!=nil||out.panicFailure!=nil{
        util.Violation("scoped CLI source consumer requires its own new Main owner")
    }
    verifier,executor:=out.verifier,out.executor
    out.preflightEntered=true
    config,code,proceed,unavailable:=r.prepareRunnerConfig(args,out.cliExitOwner)
    out.preflightReturned=true
    if unavailable!=nil{
        out.preflightUnavailableConfig=&config
        out.unavailable=unavailable
        return
    }
    if !proceed{
        out.code=code
        out.completed=scopedSourceRunnerPreflightCompleted
        out.exitCodeKnown=true
        return
    }
    concrete,known:=verifier.(*Gobra)
    if !known||concrete==nil||!sourceRunnerExecutorPresent(executor){
        out.unavailable=scopedPackageTerminalUnavailable{"actual CLI source verifier/executor"}
        return
    }
    suite,err:=concrete.runScopedSourceSuite(config,executor,&out.suite,out.cliExitOwner)
    if err!=nil{
        out.unavailable=err
        return
    }
    if suite==nil||suite!=out.suite||suite.summary==nil{
        out.unavailable=scopedPackageTerminalUnavailable{"actual CLI source suite summary"}
        return
    }
    out.code=runnerResultExitCode(suite.summary)
    out.completed=scopedSourceRunnerSuiteCompleted
    out.exitCodeKnown=true
    return
}

// The original suite's mutable accounting is retained across actual
// late mapped callbacks (source timeout can return before their exit).
// The same mutex protects warningCount/allVerifierErrors as ordinary.
type scopedSuiteAccounting struct{
    mu sync.Mutex
    warningCount int
    allVerifierErrors []reporting.VerifierError
    allTimeoutErrors []*reporting.TimeoutError
    allExceptionErrors []*reporting.ExceptionError
    infrastructure []reporting.PackageInfrastructureIssue
}

// The actual source suite retains its one collector and each separate
// package operation; unknown or still-open producers are not discarded.
// summary remains nil until every actual package is independently ready
// at the explicit source-request admission boundary and the original
// final summary body returns. An unadmitted suite retains its owners.
type scopedSuiteOwnerObservation struct{
    config frontend.Config
    name string
    collector *reporting.StatsCollector
    accounting *scopedSuiteAccounting
    packages []scopedPackageOwnerObservation
    iterationCompleted bool // actual source foreach returned
    summary reporting.VerifierResult
}

// This predicate records only genuine admitted native package/report
// retirement: terminal proof, completed original TaskFinished/branch/
// report scope, actual outer producer drain, then observation of the
// exact retired Stats token with no retained task slot and a concrete
// source reporter that never retains a lazy message. It does NOT
// certify all required phases, request Seal or a verifier result.
func (p scopedPackageOwnerObservation) sourceRetirementObserved()bool{
    if !p.ownerReturned||p.unavailable!=nil||p.launch==nil||p.outerDone==nil||!p.launch.sourceTerminalProved(){return false}
    select{
    case <-p.outerDone:
        // This actual producer boundary precedes any token inspection.
        return p.launch.request.SourceReportsRetired()
    default:return false
    }
}

// The source post-loop admission is not an arbitrary producer wait.
// A successful mapped Unit with the actual pipeline terminal and
// TaskFinished callback receipts proves the outer gate, mapper and
// transfer completed their real body work. A finite waiter, if any,
// has delivered its real value; an infinite/ready wait created no
// extra waiter. The package owner has returned and released its root.
// The same outer tree may still be open after the Unit Future's
// completion. An already-closed exact channel needs no executor
// assumption. For an open channel wait only with the concrete default
// executor captured at actual launch: its private native fixed-pool
// Execute returns after admission, never invokes the body inline or
// waits on the published result. An open custom executor could publish
// Unit then block in Execute; unknown must remain unresolved.
func (p scopedPackageOwnerObservation) joinSuccessfulMappedSource()bool{
    if !p.ownerReturned||p.unavailable!=nil||p.timedOut||p.waited.Failure!=nil||p.launch==nil||
        p.launch.request==nil||p.outerDone==nil||
        !p.launch.sourceTerminalProved()||!p.launch.sourceTaskFinishedReported(){return false}
    outer,owned:=p.launch.request.GobraVerificationProducersDone()
    if !owned||outer!=p.outerDone{return false}
    select{case <-outer:return true;default:}
    if !p.launch.matchesNativeDefaultExecutor(){return false}
    <-outer
    return true
}

// Actual timeout branch with a genuinely successful late mapped
// Unit, but only if the complete producer tree is already closed.
// This is a nonblocking observation. Source timeout does not permit
// waiting for the mapper, replaying its accounting, or inferring
// that a completed raw verification Future is its mapped Unit.
func (p scopedPackageOwnerObservation) sourceTimeoutMappedClosed()bool{
    if !p.timedOut||!p.timeoutReportReturned||!p.ownerReturned||p.unavailable!=nil||
        p.launch==nil||p.launch.request==nil||p.outerDone==nil||
        !p.launch.sourceTerminalProved()||!p.launch.sourceTaskFinishedReported()||
        p.launch.accountingFuture==nil{return false}
    outer,owned:=p.launch.request.GobraVerificationProducersDone()
    if !owned||outer!=p.outerDone{return false}
    select{case <-outer:default:return false}
    value,done:=p.launch.accountingFuture.Value()
    return done&&value.Failure==nil
}

// A later actual suite consumer may observe all source package/report
// retirements without waiting on an unresolved owner, forcing its
// holder closed, or admitting any semantic result. Empty actual source
// map yields no package producers; no count substitutes for receipts.
func (s *scopedSuiteOwnerObservation) sourceRetirementsObserved()bool{
    if s==nil||!s.iterationCompleted{return false}
    for _,p:=range s.packages{if !p.sourceRetirementObserved(){return false}}
    return true
}

// Genuine suite summary requires each actual package's separately
// retained successful Seal, not merely a sealed flag that could have
// arisen from a failed admission. Recheck real retirement and exact
// immutable evidence before the actual normal source Main finally.
func (s *scopedSuiteOwnerObservation) sourceSealsObserved()bool{
    if s==nil||s.summary==nil||!s.sourceRetirementsObserved(){return false}
    for _,p:=range s.packages{
        if !p.sealReady||p.launch==nil||p.launch.request==nil{return false}
        observed:=p.launch.request.Evidence().ObserveSourcePhases()
        if !observed.Sealed||observed.Pending!=0||observed.Interrupted||observed.IssueCount!=0||
            observed.Begun!=observed.Required||observed.Finished!=observed.Required||
            observed.SourceTypeCheckDemand!=observed.SourceTypeCheckStarted||
            observed.SourceReportDemand!=observed.SourceReportStarted{return false}
    }
    return true
}

// The actual source CLI-produced immutable config map determines package
// traversal. No sorted/native map fallback if its source occurrence
// or public projection is unavailable. Each package retains its own
// actual merged source Config and the validated Either stop boundary.
// Continue subsequent source package owners, even after actual timeout
// or exception, retaining unresolved earlier requests instead of
// manufacturing closure or dropping their root/late accounting state.
func (g *Gobra) runScopedSourceSuite(config frontend.Config,executor util.GobraExecutionContext,retained **scopedSuiteOwnerObservation,exitOwner *frontend.ScopedCLIExitOwner)(*scopedSuiteOwnerObservation,error){
    if retained==nil||*retained!=nil||exitOwner==nil{util.Violation("scoped suite requires its own unused retained Main slot")}
    packages,known:=config.ScopedSourcePackageKeys()
    if !known{return nil,scopedPackageTerminalUnavailable{"actual suite source package map"}}
    name:=g.Name()
    collector:=reporting.NewScopedSourceStatsCollector(config.Reporter)
    accounting:=new(scopedSuiteAccounting)
    // Gobra.scala71 captures immutable source Map.size once before
    // hook registration and package iteration. packages is its exact
    // retained source keys projection, not a later mutable native map.
    isVerifyingMultiplePackages:=len(packages)!=1
    suite:=&scopedSuiteOwnerObservation{config:config,name:name,collector:collector,accounting:accounting,
        packages:make([]scopedPackageOwnerObservation,0,len(packages))}
    // Keep the actual suite before hook registration or any package
    // launch. A source panic may leave a partially entered owner.
    *retained=suite
    registerPackageStatsShutdown(config,collector)
    for _,pkg:=range packages{
        // Retain exactly this actual iteration before verification.
        // A launch panic must not erase its partial request/root.
        suite.packages=append(suite.packages,scopedPackageOwnerObservation{})
        slot:=&suite.packages[len(suite.packages)-1]
        g.runScopedPackageOwner(pkg,config,collector,executor,name,isVerifyingMultiplePackages,
            &accounting.mu,&accounting.warningCount,&accounting.allVerifierErrors,
            &accounting.allTimeoutErrors,&accounting.allExceptionErrors,&accounting.infrastructure,slot,exitOwner)
    }
    suite.iterationCompleted=true
    // Source Gobra.scala146–182 follows the actual package loop with
    // final Stats/warning/error reads and the aggregate result. The
    // selected request owner must first establish its real terminal,
    // reporting and phase completion; the source loop's return alone
    // is not that proof. Validate the whole suite before any Seal.
    // Snapshot all actually timed-out owners at the entry to this
    // source post-loop admission. Never let a later join on another
    // completed package turn an unresolved timeout into an admitted
    // late mapper that was still active at the original summary.
    for _,p:=range suite.packages{
        if p.timedOut&&!p.sourceTimeoutMappedClosed(){
            return suite,scopedPackageTerminalUnavailable{"actual timeout mapped Unit already closed at suite boundary"}
        }
    }
    terminals:=make([]info.ScopedSourcePipelineTerminal,len(suite.packages))
    for i,p:=range suite.packages{
        if p.unavailable!=nil{return suite,p.unavailable}
        if p.waited.Failure!=nil&&!p.joinSourceExceptionMapped(){
            return suite,scopedPackageTerminalUnavailable{"actual source NonFatal mapped failure producer join"}
        }
        if !p.timedOut&&p.waited.Failure==nil&&!p.joinSuccessfulMappedSource(){
            return suite,scopedPackageTerminalUnavailable{"actual successful mapped source producer join"}
        }
        terminal,known:=p.sourcePhaseObservation()
        if !known{return suite,scopedPackageTerminalUnavailable{"actual suite source phase admission"}}
        terminals[i]=terminal
    }

    // Each private request has joined its actual producer trees and
    // retired its concrete source report holder. Seal once, rechecking
    // the original branch policy and independent demand evidence.
    for i,p:=range suite.packages{
        disposition:=p.launch.request.Evidence().SealSourcePipelineAtAdmission(terminals[i])
        if disposition.Status!=info.ScopedRequestReady{
            return suite,scopedPackageTerminalUnavailable{"actual suite source request seal"}
        }
        suite.packages[i].sealReady=true
    }
    // Invoke the actual final source body at its original place and
    // with the same source collector/accounting cells. No summary or
    // semantic result is manufactured for an unresolved package.
    suite.summary=summarizePackageSuite(config,name,collector,isVerifyingMultiplePackages,
        &accounting.mu,&accounting.warningCount,&accounting.allVerifierErrors,
        &accounting.allTimeoutErrors,&accounting.allExceptionErrors,&accounting.infrastructure)
    return suite,nil
}

// Validate the actual source Either stop only after all real producer
// and source report retirement. Timeout/exception/unknown are not
// successful mapped Unit receipts, even if other work later joins.
func (p scopedPackageOwnerObservation) sourcePhaseObservation()(info.ScopedSourcePipelineTerminal,bool){
    if p.waited.Failure!=nil{
        if !p.sourceExceptionMappedClosed()||!p.sourceRetirementObserved(){return 0,false}
        terminal:=info.ScopedSourceVerifyNonFatalFailure
        if !p.launch.request.Evidence().SourcePipelineReady(terminal){return 0,false}
        return terminal,true
    }
    if (p.timedOut&&!p.sourceTimeoutMappedClosed())||!p.sourceRetirementObserved()||!p.launch.sourceTaskFinishedReported(){
        return 0,false
    }
    terminal,known:=p.launch.trace.sourceTerminalBoundary()
    if !known||!p.launch.request.Evidence().SourcePipelineReady(terminal){return 0,false}
    return terminal,true
}
