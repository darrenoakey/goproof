// Private request-local attribution evidence carrier. No ambient/global owner.
package info

import (
	"sync"

	"gobra-direct/frontend/sourcebase"
)

type ScopedRequestPhase uint8

const (
	ScopedRequestTypeCheck ScopedRequestPhase = 1 << iota
	ScopedRequestReport
	ScopedRequestDesugar
	ScopedRequestEncode
)

type ScopedRequestAdmission uint8

const (
	ScopedRequestIncomplete ScopedRequestAdmission = iota
	ScopedRequestTechnicalIssue
	ScopedRequestReady
)

type ScopedRequestDisposition struct {
	Status ScopedRequestAdmission
	IssueCount int
}

// One instance pertains to one Verify invocation, never a TypeInfo cache
// entry or all packages. Source code explicitly declares required operations.
type ScopedRequestEvidence struct {
	mu sync.Mutex
	required ScopedRequestPhase
    // Distinct named suite mode. The merged source config binds only
    // on its actual Right continuation; no pre-merge phase mask.
    sourcePipeline bool
    sourcePipelineConfig *ScopedSourcePipelineConfig
	finished ScopedRequestPhase
	// Demand is recorded only when an actual source operation reserves work.
	begun ScopedRequestPhase
    // Actual source CheckSources Errors call demand, separately counted
    // from the concrete owner operation reservation.
    sourceTypeCheckDemand,sourceTypeCheckStarted uint64
    sourceReportDemand,sourceReportStarted uint64
	pending uint64
    // The actual Check producer tree has one launch reservation. Its
    // separate drain signal cannot wait on deferred Stats holders.
    typeCheckProducers uint64
    typeCheckProducerDone chan struct{}
    // Separate Gobra-owned outer/later-stage producer tree. This does
    // not certify internal Viper task or server stream completion.
    gobraVerificationProducers uint64
    gobraVerificationProducerDone chan struct{}
    // Actual source verification pipeline subset: config through merge
    // including backend wrapper callbacks, but NOT the enclosing package
    // accounting mapper or its timeout waiter. Its separate drain can
    // precede TaskFinished without waiting for the mapper itself.
    gobraPipelineProducers uint64
    gobraPipelineProducerDone chan struct{}
	interrupted bool
	sealed bool
	issues map[sourcebase.ScopedTechnicalEvidence]struct{}
}

type ScopedRequestOperation struct {
	request *ScopedRequestEvidence
	phase ScopedRequestPhase
	done bool // guarded by request.mu
}

// ScopedRequestJoin holds a real producer or deferred consumer lifetime
// open. Unlike an operation, it has no attribution scope and never marks a
// phase finished. A Stats task holder reserves its separate join on actual
// success-message consumption, releasing only on retirement after entered
// work joins. Check producers release only when their actual bodies exit.
type ScopedRequestJoin struct {
	request *ScopedRequestEvidence
    typeCheckProducer bool
    gobraVerificationProducer bool
    gobraPipelineProducer bool
	done bool // guarded by request.mu
}

func (r *ScopedRequestEvidence) BeginJoin() (*ScopedRequestJoin,bool) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.sealed { return nil,false }
	r.pending++
	return &ScopedRequestJoin{request:r},true
}

// BeginTypeCheckProducerRoot is reserved once at the actual scoped
// Check entry before it can submit anything, including parse-failure
// and synchronous rejection paths. The launch reservation is held until
// that call really exits, not until its returned Future completes.
func (r *ScopedRequestEvidence) BeginTypeCheckProducerRoot() (*ScopedRequestJoin,bool) {
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.typeCheckProducerDone!=nil{return nil,false}
    r.typeCheckProducerDone=make(chan struct{})
    r.typeCheckProducers=1
    r.pending++
    return &ScopedRequestJoin{request:r,typeCheckProducer:true},true
}

// BeginTypeCheckProducer is called by the existing actual producer tree.
// Each parent reserves children before enqueue or goroutine creation,
// while its own reservation remains outstanding. At zero no producer can
// create a new child: the drain closes atomically and admission stays shut.
// Unknown executor admission holds its existing reservation unresolved.
func (r *ScopedRequestEvidence) BeginTypeCheckProducer() (*ScopedRequestJoin,bool) {
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.typeCheckProducerDone==nil||r.typeCheckProducers==0{return nil,false}
    r.typeCheckProducers++
    r.pending++
    return &ScopedRequestJoin{request:r,typeCheckProducer:true},true
}

// TypeCheckProducersDone reports only the real launch/continuation/job
// tree's lifetime. No begun root means no receipt. Closed means their
// actual bodies have joined, not a semantic result, not a Stats-holder
// retirement and not phase completion. A caller may observe the signal
// under its existing source timeout, but cannot force it closed.
func (r *ScopedRequestEvidence) TypeCheckProducersDone() (<-chan struct{},bool) {
    r.mu.Lock()
    defer r.mu.Unlock()
    return r.typeCheckProducerDone,r.typeCheckProducerDone!=nil
}

// The future actual outer scoped verification owner reserves this once
// before its first source continuation or timeout waiter is created.
// Its launch lifetime, like the Check producer root, is not a verdict.
func (r *ScopedRequestEvidence) BeginGobraVerificationProducerRoot() (*ScopedRequestJoin,bool) {
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.gobraVerificationProducerDone!=nil{return nil,false}
    r.gobraVerificationProducerDone=make(chan struct{})
    r.gobraVerificationProducers=1
    r.pending++
    return &ScopedRequestJoin{request:r,gobraVerificationProducer:true},true
}
func (r *ScopedRequestEvidence) BeginGobraVerificationProducer() (*ScopedRequestJoin,bool) {
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.gobraVerificationProducerDone==nil||r.gobraVerificationProducers==0{return nil,false}
    r.gobraVerificationProducers++
    r.pending++
    return &ScopedRequestJoin{request:r,gobraVerificationProducer:true},true
}
// Only Gobra-owned launch, continuations and waits. Independent Viper
// inner-task and server-stream receipts are still required before an
// outer source caller may retire all reports or Seal.
func (r *ScopedRequestEvidence) GobraVerificationProducersDone() (<-chan struct{},bool) {
    r.mu.Lock()
    defer r.mu.Unlock()
    return r.gobraVerificationProducerDone,r.gobraVerificationProducerDone!=nil
}

// A pipeline reservation is also exactly ONE outer Gobra producer;
// do not double-count pending or make pipeline zero mean all work joined.
// Begin its separate source root while the actual package root is held.
func (r *ScopedRequestEvidence) BeginGobraPipelineProducerRoot()(*ScopedRequestJoin,bool){
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.gobraVerificationProducerDone==nil||r.gobraVerificationProducers==0||
        r.gobraPipelineProducerDone!=nil{return nil,false}
    r.gobraPipelineProducerDone=make(chan struct{})
    r.gobraPipelineProducers=1
    r.gobraVerificationProducers++
    r.pending++
    return &ScopedRequestJoin{request:r,gobraVerificationProducer:true,gobraPipelineProducer:true},true
}
func (r *ScopedRequestEvidence) BeginGobraPipelineProducer()(*ScopedRequestJoin,bool){
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.gobraPipelineProducerDone==nil||r.gobraPipelineProducers==0||
        r.gobraVerificationProducers==0{return nil,false}
    r.gobraPipelineProducers++
    r.gobraVerificationProducers++
    r.pending++
    return &ScopedRequestJoin{request:r,gobraVerificationProducer:true,gobraPipelineProducer:true},true
}
// Only the actual reserved config-through-merge source producer bodies.
// Its close cannot certify Check's separate dependency producer tree,
// deferred Stats holders, native Viper/stream completion or a verdict.
func (r *ScopedRequestEvidence) GobraPipelineProducersDone()(<-chan struct{},bool){
    r.mu.Lock()
    defer r.mu.Unlock()
    return r.gobraPipelineProducerDone,r.gobraPipelineProducerDone!=nil
}

func (j *ScopedRequestJoin) Release() {
	r:=j.request
	r.mu.Lock()
	defer r.mu.Unlock()
	if j.done { panic("scoped request join already released") }
	j.done=true
	r.pending--
    if j.typeCheckProducer {
        r.typeCheckProducers--
        if r.typeCheckProducers==0 {
            close(r.typeCheckProducerDone)
        }
    }
    if j.gobraPipelineProducer {
        r.gobraPipelineProducers--
        if r.gobraPipelineProducers==0{close(r.gobraPipelineProducerDone)}
    }
    if j.gobraVerificationProducer {
        r.gobraVerificationProducers--
        if r.gobraVerificationProducers==0 {
            close(r.gobraVerificationProducerDone)
        }
    }
}

func NewScopedRequestEvidence(required ScopedRequestPhase) *ScopedRequestEvidence {
	if required==0 || required & ^(ScopedRequestTypeCheck|ScopedRequestReport|ScopedRequestDesugar|ScopedRequestEncode)!=0 {
		panic("scoped request evidence requires an explicit admissible phase set")
	}
	return &ScopedRequestEvidence{required:required}
}

// ScopedSourcePipelineConfig is the five original conditional source
// predicates (Gobra.scala305–401), captured from the actual merged
// Config, not an operation mask or a replacement phase callback.
type ScopedSourcePipelineConfig struct {
    Parse,Check,Desugar,Encode,Verify bool
}

// ScopedSourcePipelineTerminal names the validated original Either
// or separately typed final Verify NonFatal failure boundary. Complete
// means actual final Right, never the failed Future alternative.
type ScopedSourcePipelineTerminal uint8
const (
    ScopedSourceConfigLeft ScopedSourcePipelineTerminal=iota
    ScopedSourceParseLeft
    ScopedSourceAfterParseLeft
    ScopedSourceCheckLeft
    ScopedSourceAfterCheckLeft
    ScopedSourceDesugarLeft
    ScopedSourceAfterDesugarLeft
    ScopedSourceTransformLeft
    ScopedSourceAfterTransformLeft
    ScopedSourceEncodeLeft
    ScopedSourceAfterEncodeLeft
    ScopedSourceVerifyLeft
    ScopedSourcePipelineComplete
    ScopedSourceVerifyNonFatalFailure // typed source exception, never semantic Either
)

// This distinct constructor is selected only by the actual package
// root; the standalone explicit-mask constructor remains unchanged.
func NewScopedSourcePipelineEvidence()*ScopedRequestEvidence{
    return &ScopedRequestEvidence{sourcePipeline:true}
}
func (r *ScopedRequestEvidence) BindSourcePipelineConfig(config ScopedSourcePipelineConfig)bool{
    r.mu.Lock()
    defer r.mu.Unlock()
    if !r.sourcePipeline||r.sealed||r.sourcePipelineConfig!=nil||r.gobraPipelineProducers==0{return false}
    r.sourcePipelineConfig=&config
    return true
}

// The mandatory source obligations follow the configured branch and
// actual Either stop, not the set of operations that happened to begin.
// A Check Left may be before any Errors call: use independent source
// Errors demand, not the concrete phase reservation. Lazy report
// demand likewise belongs only to actual consumed payloads/projections.
func (r *ScopedRequestEvidence) sourcePipelinePolicyLocked(terminal ScopedSourcePipelineTerminal)(ScopedRequestPhase,bool){
    if !r.sourcePipeline||terminal>ScopedSourceVerifyNonFatalFailure||terminal==ScopedSourceTransformLeft{
        return 0,false
    }
    if r.sourceTypeCheckDemand!=r.sourceTypeCheckStarted||r.sourceReportDemand!=r.sourceReportStarted{return 0,false}
    if terminal==ScopedSourceConfigLeft{
        return 0,r.sourcePipelineConfig==nil&&r.sourceTypeCheckDemand==0&&r.sourceReportDemand==0&&r.typeCheckProducerDone==nil
    }
    c:=r.sourcePipelineConfig
    if c==nil{return 0,false}
    // A disabled guarded stage is an original Left(Skipped). It
    // cannot be passed to reach any later stage or checkpoint.
    if (!c.Parse&&terminal>ScopedSourceParseLeft)||(!c.Check&&terminal>ScopedSourceCheckLeft)||
        (!c.Desugar&&terminal>ScopedSourceDesugarLeft)||(!c.Encode&&terminal>ScopedSourceEncodeLeft)||
        (!c.Verify&&terminal>ScopedSourceVerifyLeft){return 0,false}
    checkSelected:=c.Check&&terminal>=ScopedSourceCheckLeft
    if checkSelected!=(r.typeCheckProducerDone!=nil){return 0,false}
    if !checkSelected&&(r.sourceTypeCheckDemand!=0||r.sourceReportDemand!=0){return 0,false}
    // A real Check Right cannot bypass the selected Errors call(s).
    if terminal>ScopedSourceCheckLeft&&r.sourceTypeCheckDemand==0{return 0,false}
    var required ScopedRequestPhase
    if r.sourceTypeCheckDemand!=0{required|=ScopedRequestTypeCheck}
    if r.sourceReportDemand!=0{required|=ScopedRequestReport}
    if c.Desugar&&terminal>=ScopedSourceDesugarLeft{required|=ScopedRequestDesugar}
    if c.Encode&&terminal>=ScopedSourceEncodeLeft{required|=ScopedRequestEncode}
    return required,true
}
func (r *ScopedRequestEvidence) sourcePipelineReadyLocked(terminal ScopedSourcePipelineTerminal)(ScopedRequestPhase,bool){
    required,known:=r.sourcePipelinePolicyLocked(terminal)
    if !known||r.sealed||r.pending!=0||r.interrupted||len(r.issues)!=0||
        r.gobraVerificationProducerDone==nil||r.gobraVerificationProducers!=0||
        r.gobraPipelineProducerDone==nil||r.gobraPipelineProducers!=0||r.typeCheckProducers!=0||
        r.begun!=required||r.finished!=required{return required,false}
    return required,true
}

// Read-only preflight before the suite's first Seal. Only the actual
// owner, after independent terminal/report-retirement proof and a
// validated source trace, supplies the named terminal boundary.
func (r *ScopedRequestEvidence) SourcePipelineReady(terminal ScopedSourcePipelineTerminal)bool{
    r.mu.Lock()
    defer r.mu.Unlock()
    _,ready:=r.sourcePipelineReadyLocked(terminal)
    return ready
}

// One-shot source-mode admission; recheck the same policy under the
// evidence lock. A legitimate early Left may have no attribution
// phase. A missing config, producer or actual demand cannot be
// converted to success by passing an arbitrary empty mask.
func (r *ScopedRequestEvidence) SealSourcePipelineAtAdmission(terminal ScopedSourcePipelineTerminal)ScopedRequestDisposition{
    r.mu.Lock()
    defer r.mu.Unlock()
    if !r.sourcePipeline||r.sealed{panic("invalid source pipeline seal")}
    required,ready:=r.sourcePipelineReadyLocked(terminal)
    r.sealed=true
    if len(r.issues)!=0{return ScopedRequestDisposition{Status:ScopedRequestTechnicalIssue,IssueCount:len(r.issues)}}
    if !ready{return ScopedRequestDisposition{Status:ScopedRequestIncomplete}}
    r.required=required
    return ScopedRequestDisposition{Status:ScopedRequestReady}
}

// ObserveSourceTypeCheckDemand is invoked only at the actual selected
// CheckSources Errors call after successful dependency partition and
// owner readiness. Parse/cycle/failed-dependency Left never enters this
// call. A demand is not a completed phase or a producer reservation.
func (r *ScopedRequestEvidence) ObserveSourceTypeCheckDemand() bool {
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.typeCheckProducers==0{return false}
    r.sourceTypeCheckDemand++
    return true
}

// ObserveSourceReportDemand records only an actual lazy reporter or
// admitted deferred Stats projection call. A message's construction or
// holder creation is not a demand. The real enclosing producer/holder
// must still be outstanding, and this count never completes a phase.
func (r *ScopedRequestEvidence) ObserveSourceReportDemand() bool {
    r.mu.Lock()
    defer r.mu.Unlock()
    if r.sealed||r.pending==0{return false}
    r.sourceReportDemand++
    return true
}

// Begin reserves a real top-level operation before its evaluation or enqueue.
// Once the request is sealed, no late semantic reporter work can be admitted.
func (r *ScopedRequestEvidence) Begin(phase ScopedRequestPhase) (*ScopedRequestOperation,bool) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.sealed { return nil,false }
	switch phase {
	case ScopedRequestTypeCheck,ScopedRequestReport,ScopedRequestDesugar,ScopedRequestEncode:
	default: panic("scoped request operation must have one known phase")
	}
    if phase==ScopedRequestTypeCheck{r.sourceTypeCheckStarted++}
    if phase==ScopedRequestReport{r.sourceReportStarted++}
	r.begun|=phase
	r.pending++
	return &ScopedRequestOperation{request:r,phase:phase},true
}

// finish receives a copied snapshot, not a foreign goroutine's live scope.
func (op *ScopedRequestOperation) finish(snapshot []sourcebase.ScopedTechnicalEvidence, completed bool) {
	r:=op.request
	r.mu.Lock()
	defer r.mu.Unlock()
	if op.done { panic("scoped request operation already finished") }
	op.done=true
	r.pending--
	if completed { r.finished|=op.phase
	} else { r.interrupted=true }
	for _,e:=range snapshot {
		if r.issues==nil { r.issues=make(map[sourcebase.ScopedTechnicalEvidence]struct{}) }
		r.issues[e]=struct{}{}
	}
}

// RunScopedRequestOperation is called by a real scope-producing public root,
// on that root's synchronous evaluation stack, not by an outer wrapper around
// legacy APIs which create other uncaptured scopes.
func RunScopedRequestOperation[T any](op *ScopedRequestOperation,s *sourcebase.AttributeScope,compute func(*sourcebase.AttributeScope) T) T {
	if op==nil || s==nil || compute==nil { panic("scoped request operation requires reserved work and its real scope") }
	completed:=false
	defer func() { op.finish(s.ScopedTechnicalEvidence(),completed) }()
	result:=compute(s)
	completed=true
	return result
}

// SealAtAdmission does not wait or certify coverage it was not given.
// It is a one-shot decision; reaching it with pending or missing phases is
// infrastructure-incomplete, not semantic failure or a reason to try again.
func (r *ScopedRequestEvidence) SealAtAdmission() ScopedRequestDisposition {
	r.mu.Lock()
	defer r.mu.Unlock()
    if r.sourcePipeline { panic("source pipeline requires its named seal") }
	if r.sealed { panic("scoped request evidence already sealed") }
	r.sealed=true
	if len(r.issues)!=0 { return ScopedRequestDisposition{Status:ScopedRequestTechnicalIssue,IssueCount:len(r.issues)} }
	if r.pending!=0 || r.interrupted || r.finished&r.required!=r.required {
		return ScopedRequestDisposition{Status:ScopedRequestIncomplete}
	}
	return ScopedRequestDisposition{Status:ScopedRequestReady}
}

// SourcePhaseObservation is a read-only snapshot under the real request
// monitor, not a verdict or permission to Seal. The original explicit
// required mask remains separately visible and is not replaced here.
type ScopedSourcePhaseObservation struct {
    Required, Begun, Finished ScopedRequestPhase
    Pending uint64
    SourceTypeCheckDemand,SourceTypeCheckStarted uint64
    SourceReportDemand,SourceReportStarted uint64
    Interrupted, Sealed bool
    IssueCount int
}
func (r *ScopedRequestEvidence) ObserveSourcePhases() ScopedSourcePhaseObservation {
    r.mu.Lock()
    defer r.mu.Unlock()
    return ScopedSourcePhaseObservation{
        Required:r.required,Begun:r.begun,Finished:r.finished,
        SourceTypeCheckDemand:r.sourceTypeCheckDemand,SourceTypeCheckStarted:r.sourceTypeCheckStarted,
        SourceReportDemand:r.sourceReportDemand,SourceReportStarted:r.sourceReportStarted,
        Pending:r.pending,Interrupted:r.interrupted,Sealed:r.sealed,
        IssueCount:len(r.issues),
    }
}
