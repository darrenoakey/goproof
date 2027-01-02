// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Pinned Gobra Gobra.scala:211–236. Actual selected source EitherT
// continuation observations; no new Future transformation or admission.
package gobra

import (
    "sync"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/reporting"
    "gobra-direct/util"
)

type scopedSourcePipelineStep uint8
const (
    scopedSourceConfig scopedSourcePipelineStep=iota
    scopedSourceParse
    scopedSourceAfterParse
    scopedSourceCheck
    scopedSourceAfterCheck
    scopedSourceDesugar
    scopedSourceAfterDesugar
    scopedSourceTransform
    scopedSourceAfterTransform
    scopedSourceEncode
    scopedSourceAfterEncode
    scopedSourceVerify
    scopedSourcePipelineSteps
)
type scopedSourceStepState uint8
const (
    scopedSourceStepNotEntered scopedSourceStepState=iota
    scopedSourceStepEntered
    scopedSourceStepRight
    scopedSourceStepLeft
    scopedSourceStepFutureFailure
)
type scopedSourceStepObservation struct{
    state scopedSourceStepState
    negative reporting.NegativeVerifierResult
    failure any
}

// One actual request's linear source pipeline. The selected callsites
// record entry before the source operation and its actual result inside
// the already-required source continuation. A native synchronous
// panic/rejected continuation may leave an entered step unresolved;
// no inferred success or semantic result. Actual producer joins and
// backend/report retirement remain independent prerequisites.
type scopedSourcePipelineTrace struct{
    mu sync.Mutex
    steps [scopedSourcePipelineSteps]scopedSourceStepObservation
    configPolicy *scopedSourceConfigPhasePolicy
    merged bool
    mergedResult reporting.VerifierResult
    // Separate actual failed-Future path, never an Either result.
    mergeFailureSeen bool
    mergeFailure any
    verifyFuture *util.Future[stepResult[reporting.VerifierResult]]
}
// Gobra.scala214,305–401: only the actual Right value of the in-file
// merged Config selects each conditional source operation. Keep the five
// flags from that occurrence, not the outer package Config, not a mask
// inferred from operations that happened to execute. The checkpoints
// still read the actual mutable abort signal on their original calls.
type scopedSourceConfigPhasePolicy struct{
    parse,check,desugar,encode,verify bool
}
func (t *scopedSourcePipelineTrace) bindMergedSourceConfig(config frontend.Config){
    t.mu.Lock()
    defer t.mu.Unlock()
    if t.merged||t.mergeFailureSeen||t.configPolicy!=nil||t.steps[scopedSourceConfig].state!=scopedSourceStepRight||
        t.steps[scopedSourceParse].state!=scopedSourceStepNotEntered{
        util.Violation("scoped source phase policy requires the actual merged Config continuation")
    }
    t.configPolicy=&scopedSourceConfigPhasePolicy{
        parse:config.ShouldParse,check:config.ShouldTypeCheck,desugar:config.ShouldDesugar,
        encode:config.ShouldViperEncode,verify:config.ShouldVerify,
    }
}
func (p *scopedSourceConfigPhasePolicy) enabled(step scopedSourcePipelineStep)(bool,bool){
    switch step{
    case scopedSourceParse:return p.parse,true
    case scopedSourceCheck:return p.check,true
    case scopedSourceDesugar:return p.desugar,true
    case scopedSourceEncode:return p.encode,true
    case scopedSourceVerify:return p.verify,true
    default:return false,false
    }
}

func (t *scopedSourcePipelineTrace) enter(step scopedSourcePipelineStep){
    t.mu.Lock();defer t.mu.Unlock()
    if step>=scopedSourcePipelineSteps||t.merged||t.mergeFailureSeen||t.steps[step].state!=scopedSourceStepNotEntered||
        (step>0&&t.steps[step-1].state!=scopedSourceStepRight){
        util.Violation("scoped source pipeline step entry order")
    }
    t.steps[step].state=scopedSourceStepEntered
}
func (t *scopedSourcePipelineTrace) observeLocked(step scopedSourcePipelineStep,isLeft bool,negative reporting.NegativeVerifierResult,failure any){
    if step>=scopedSourcePipelineSteps||t.merged||t.mergeFailureSeen||t.steps[step].state!=scopedSourceStepEntered{
        util.Violation("scoped source pipeline step result order")
    }
    switch{
    case failure!=nil:t.steps[step]=scopedSourceStepObservation{state:scopedSourceStepFutureFailure,failure:failure}
    case isLeft:t.steps[step]=scopedSourceStepObservation{state:scopedSourceStepLeft,negative:negative}
    default:t.steps[step]=scopedSourceStepObservation{state:scopedSourceStepRight}
    }
}
func (t *scopedSourcePipelineTrace) observe(step scopedSourcePipelineStep,isLeft bool,negative reporting.NegativeVerifierResult,failure any){
    t.mu.Lock();defer t.mu.Unlock()
    t.observeLocked(step,isLeft,negative,failure)
}
func (t *scopedSourcePipelineTrace) observeMerge(res stepResult[reporting.VerifierResult]){
    t.mu.Lock();defer t.mu.Unlock()
    if t.merged||t.mergeFailureSeen{util.Violation("scoped source pipeline merge already observed")}
    if t.steps[scopedSourceVerify].state==scopedSourceStepEntered{
        // The final source Verify step has no next flatMap; its actual
        // Either is consumed by the existing merge mapper.
        t.observeLocked(scopedSourceVerify,res.IsLeft,res.Left,nil)
    }else{
        // An earlier actual Left bypassed all later source operations.
        // A native Future failure does not reach this merge mapper.
        if !res.IsLeft{util.Violation("scoped source pipeline merge without final source step")}
        found:=false
        for _,s:=range t.steps{if s.state==scopedSourceStepLeft{found=true;break}}
        if !found{util.Violation("scoped source pipeline merge without actual source Left")}
    }
    t.merged=true
    if res.IsLeft{t.mergedResult=res.Left}else{t.mergedResult=res.Right}
}

// The actual final Verify operation returned its native intermediate
// Future. Keep that exact occurrence before handing it to the original
// outer continuation; a synchronous throw before return cannot be
// mistaken for a failed final Verify Future.
func (t *scopedSourcePipelineTrace) bindVerifyFuture(operation reporting.IntermediateVerifierResult[reporting.VerifierResult]){
    t.mu.Lock();defer t.mu.Unlock()
    if t.merged||t.mergeFailureSeen||t.verifyFuture!=nil||t.steps[scopedSourceVerify].state!=scopedSourceStepEntered||operation.Value==nil{
        util.Violation("scoped source final Verify Future binding")
    }
    t.verifyFuture=operation.Value
}

// Actual merge map's failure branch forwards the native failure
// untouched and never invokes the semantic mapper. Record only the
// failure observed there; no earlier/unreturned step is fabricated.
func (t *scopedSourcePipelineTrace) observeMergeFailure(failure any){
    t.mu.Lock();defer t.mu.Unlock()
    if t.merged||t.mergeFailureSeen||failure==nil{util.Violation("scoped source pipeline failed merge observation")}
    t.mergeFailureSeen=true
    t.mergeFailure=failure
}

// Read-only actual failed final Verify/merge observations. A later
// typed source exception owner, after all real producer joins, must
// establish admissible source identity and NonFatal classification.
// No comparison of arbitrary native panic values and no terminal
// policy, successful Either, or Seal claim here.
func (t *scopedSourcePipelineTrace) sourceVerifyFutureFailures()(any,any,bool){
    if t==nil{return nil,nil,false}
    t.mu.Lock()
    defer t.mu.Unlock()
    if t.merged||!t.mergeFailureSeen||t.mergeFailure==nil||t.configPolicy==nil||!t.configPolicy.verify||
        t.verifyFuture==nil||t.steps[scopedSourceVerify].state!=scopedSourceStepEntered{return nil,nil,false}
    for i:=scopedSourceConfig;i<scopedSourceVerify;i++{
        if t.steps[i].state!=scopedSourceStepRight{return nil,nil,false}
    }
    actual,done:=t.verifyFuture.Value()
    if !done||actual.Failure==nil{return nil,nil,false}
    return actual.Failure,t.mergeFailure,true
}

// Exact original flatMapWithProducerJoin source continuation with its
// step observation inserted BEFORE the existing Either/failure branch.
// No extra scheduling boundary, no replacement producer or callback
// chosen by an external caller.
func scopedPipelineFlatMap[R,S any](executor util.FutureExecutor,operation reporting.IntermediateVerifierResult[R],
    trace *scopedSourcePipelineTrace,step scopedSourcePipelineStep,next func(R)reporting.IntermediateVerifierResult[S],
    reserve func()func(),
)reporting.IntermediateVerifierResult[S]{
    return reporting.IntermediateVerifierResult[S]{Value:transformWithProducerJoin(executor,operation.Value,
        func(value util.FutureValue[stepResult[R]])*util.Future[stepResult[S]]{
            trace.observe(step,value.Result.IsLeft,value.Result.Left,value.Failure)
            switch{
            case value.Failure!=nil:
                return completedFuture(util.FutureValue[stepResult[S]]{Failure:value.Failure})
            case value.Result.IsLeft:
                return reporting.LeftVerifierResult[S](value.Result.Left).Value
            default:return next(value.Result.Right).Value
            }
        },reserve)}
}
func scopedPipelineFlatMapUnlessAborted[R,S any](executor util.FutureExecutor,config frontend.Config,
    operation reporting.IntermediateVerifierResult[R],trace *scopedSourcePipelineTrace,step,checkpoint scopedSourcePipelineStep,
    next func(R)reporting.IntermediateVerifierResult[S],reserve func()func(),
)reporting.IntermediateVerifierResult[S]{
    return scopedPipelineFlatMap(executor,operation,trace,step,func(r R)reporting.IntermediateVerifierResult[S]{
        trace.enter(checkpoint)
        return scopedPipelineFlatMap(executor,abortCheckpoint(config),trace,checkpoint,
            func(struct{})reporting.IntermediateVerifierResult[S]{return next(r)},reserve)
    },reserve)
}

// Original source merge mapper, on the same actual Future/producer
// schedule. Failure still bypasses it; no invented terminal result.
func mergeScopedSourcePipeline(executor util.FutureExecutor,result reporting.IntermediateVerifierResult[reporting.VerifierResult],
    trace *scopedSourcePipelineTrace,reserve func()func(),
)*util.Future[reporting.VerifierResult]{
    // Same actual native mapFutureWithProducerJoin transform callback
    // and completed Future; observe only the failure branch that was
    // previously forwarded without a trace. No new scheduling layer.
    return transformWithProducerJoin(executor,result.Value,func(value util.FutureValue[stepResult[reporting.VerifierResult]])*util.Future[reporting.VerifierResult]{
        if value.Failure!=nil{
            trace.observeMergeFailure(value.Failure)
            return completedFuture(util.FutureValue[reporting.VerifierResult]{Failure:value.Failure})
        }
        res:=value.Result
        trace.observeMerge(res)
        if res.IsLeft{return completedFuture(util.FutureValue[reporting.VerifierResult]{Result:res.Left})}
        return completedFuture(util.FutureValue[reporting.VerifierResult]{Result:res.Right})
    },reserve)
}

// Pinned Gobra.scala211–236, 305–401: actual source Right stages imply
// the named operations below; Left propagates without entering later
// steps. Check Left(Failure) may precede an Errors operation (parse or
// dependency failure), so only its actually begun operation is required.
// Encode Left(Failure) occurs only after the actual translator call;
// Left(Skipped) never starts that operation. Reports are demanded only
// at actual lazy consumption, not just by the source report call.
// No requirement can be inferred from a failed/unmerged native Future.
func (t *scopedSourcePipelineTrace) sourceTerminalBoundary()(info.ScopedSourcePipelineTerminal,bool){
    if t==nil{return 0,false}
    t.mu.Lock()
    defer t.mu.Unlock()
    if !t.merged||t.mergedResult==nil{return 0,false}
    // The config failure is an actual earlier Left: no merged Right
    // occurrence exists and no later conditional policy can be known.
    // Every other admitted trace must retain the real merged Config.
    switch t.steps[scopedSourceConfig].state{
    case scopedSourceStepLeft:
        if t.configPolicy!=nil{return 0,false}
    case scopedSourceStepRight:
        if t.configPolicy==nil{return 0,false}
    default:return 0,false
    }
    terminal:=info.ScopedSourcePipelineComplete
    stopped:=false
    for i,o:=range t.steps{
        step:=scopedSourcePipelineStep(i)
        if stopped{
            if o.state!=scopedSourceStepNotEntered{return 0,false}
            continue
        }
        // There is no conditional flag for transformation or an
        // abort checkpoint. For each guarded source stage the exact
        // disabled branch is Left(Skipped); it cannot produce Right,
        // Failure or Aborted. Conversely enabled cannot yield Skipped.
        if t.configPolicy!=nil{
            if enabled,conditional:=t.configPolicy.enabled(step);conditional{
                _,failure:=o.negative.(reporting.Failure)
                skipped:=o.state==scopedSourceStepLeft&&!failure&&o.negative==reporting.Skipped
                if enabled==skipped{return 0,false}
            }
        }
        switch o.state{
        case scopedSourceStepRight:
        case scopedSourceStepLeft:
            // Failure contains a slice: do not compare that product as a
            // Go interface to a singleton or to another Failure.
            _,failure:=o.negative.(reporting.Failure)
            switch step{
            case scopedSourceConfig:
                if !failure{return 0,false}
            case scopedSourceParse,scopedSourceCheck,scopedSourceEncode:
                if !failure&&o.negative!=reporting.Skipped{return 0,false}
            case scopedSourceAfterParse,scopedSourceAfterCheck,scopedSourceAfterDesugar,scopedSourceAfterTransform,scopedSourceAfterEncode:
                if failure||o.negative!=reporting.Aborted{return 0,false}
            case scopedSourceDesugar:
                if failure||o.negative!=reporting.Skipped{return 0,false}
            case scopedSourceVerify:
                if failure||(o.negative!=reporting.Skipped&&o.negative!=reporting.Aborted){return 0,false}
            default:return 0,false
            }
            // Explicit named source boundary, not a reached phase mask.
            switch step{
            case scopedSourceConfig:terminal=info.ScopedSourceConfigLeft
            case scopedSourceParse:terminal=info.ScopedSourceParseLeft
            case scopedSourceAfterParse:terminal=info.ScopedSourceAfterParseLeft
            case scopedSourceCheck:terminal=info.ScopedSourceCheckLeft
            case scopedSourceAfterCheck:terminal=info.ScopedSourceAfterCheckLeft
            case scopedSourceDesugar:terminal=info.ScopedSourceDesugarLeft
            case scopedSourceAfterDesugar:terminal=info.ScopedSourceAfterDesugarLeft
            case scopedSourceAfterTransform:terminal=info.ScopedSourceAfterTransformLeft
            case scopedSourceEncode:terminal=info.ScopedSourceEncodeLeft
            case scopedSourceAfterEncode:terminal=info.ScopedSourceAfterEncodeLeft
            case scopedSourceVerify:terminal=info.ScopedSourceVerifyLeft
            default:return 0,false
            }
            stopped=true
        default:return 0,false
        }
    }
    if !stopped{
        // BackTranslator returns only actual Success or nonempty Failure.
        if _,failure:=t.mergedResult.(reporting.Failure);!failure&&t.mergedResult!=reporting.Success{return 0,false}
    }
    return terminal,true
}
