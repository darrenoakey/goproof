// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Silicon.scala:152–155,196–235 and VerificationPoolManager.scala:
// 89–118. Dormant observation of actual native task and pool boundaries.
// This is not a new verification algorithm or a backend/server receipt.
package silicon

import (
    "gobra-direct/viper/rt"
    "gobra-direct/viper/silver"
)

// One selected API owner calls Initialize, Verify and Stop sequentially,
// exactly once on its actual instance. Inner task and worker goroutines
// never mutate these observer fields: the API/Verify2/Stop stack owns
// them, with real task Done and pool mutex used for producer observation.
// An incomplete, failed or reused owner is not a terminal certificate.
type scopedNativeSiliconTerminal struct{
    initializeEntered bool
    verifyEntered,verifyReturned bool
    stopEntered,stopReturned bool
    ambiguous bool
    nativeVerifyEntered,nativeStopReturned bool
    poolStopCompleted bool
    verifier *Silicon
    manager *VerificationPoolManagerBase
    pool *forkJoinPool
    task *siliconFuture
}

// The selected source Gobra backend can construct this same native API
// rather than an alternative implementation. No existing callers are
// selected yet and all ordinary API constructors retain nil observer.
func NewScopedSiliconFrontendAPI(reporter silver.Reporter)*SiliconFrontendAPI{
    api:=NewSiliconFrontendAPI(reporter)
    api.scopedTerminal=&scopedNativeSiliconTerminal{}
    return api
}

// Actual Initialize completed. The source started main verifier has
// already constructed and started its lazy verification pool as a real
// stateful subcomponent. Bind only that concrete already-started owner,
// before any API Verify call. Config/initialization failure has no proof.
func (x *SiliconFrontendAPI) attachScopedTerminalAfterInitialize(){
    observed:=x.scopedTerminal
    if observed==nil||observed.ambiguous{return}
    instance:=x.SiliconInstance()
    if instance==nil||!rt.Same(instance.lifetimeState,Started)||instance.verifier==nil{return}
    var manager *VerificationPoolManagerBase
    switch m:=instance.verifier.VerificationPoolManager().(type){
    case *DefaultVerificationPoolManager:if m!=nil{manager=&m.VerificationPoolManagerBase}
    case *DependencyAnalysisAwareVerificationPoolManager:if m!=nil{manager=&m.VerificationPoolManagerBase}
    }
    if manager==nil||manager.threadPool==nil||manager.workerVerifierPool==nil||manager.workerVerifiers==nil||
        manager.scopedTerminal!=nil||instance.scopedTerminal!=nil{return}
    pool:=manager.threadPool
    pool.mu.Lock()
    if pool.isShutdown||pool.observeTerminalRuns||len(pool.threads)!=0||len(pool.submissions)!=0{
        pool.mu.Unlock()
        return
    }
    // Source pool starts with no worker threads before its first task.
    // Future actual launch increments before go, release after run's
    // complete return, including OnTermination and deferred cleanup.
    pool.observeTerminalRuns=true
    pool.mu.Unlock()
    observed.verifier,observed.manager,observed.pool=instance,manager,pool
    instance.scopedTerminal=observed
    manager.scopedTerminal=observed
}

// Call only on the same selected API's owner stack after actual Stop.
// A false result is unresolved, not proof that any task is still alive,
// and must never trigger an extra Stop, a forceful cleanup or a verdict.
// The inner task's channel closes only after the actual native callable
// returns. A consistency/phase path can return without submitting that
// task; successful observed Verify plus its exact submission hook proves
// this owner's absence of a submission. Pool cleanup requires the actual
// successful 10s awaitTermination result and worker body returns.
func (x *SiliconFrontendAPI) ScopedNativeInvocationTerminal()bool{
    observed:=x.scopedTerminal
    if observed==nil||observed.ambiguous||!observed.initializeEntered||!observed.verifyReturned||
        !observed.stopReturned||!observed.nativeStopReturned||!observed.poolStopCompleted||
        observed.verifier==nil||observed.manager==nil||observed.pool==nil||
        x.SiliconInstance()!=observed.verifier||observed.verifier.scopedTerminal!=observed||
        observed.manager.scopedTerminal!=observed||observed.manager.threadPool!=observed.pool{return false}
    if observed.task!=nil{
        select{case <-observed.task.done:default:return false}
    }
    pool:=observed.pool
    pool.mu.Lock()
    defer pool.mu.Unlock()
    return pool.observeTerminalRuns&&pool.isShutdown&&len(pool.threads)==0&&
        len(pool.submissions)==0&&pool.activeTerminalRuns==0
}
