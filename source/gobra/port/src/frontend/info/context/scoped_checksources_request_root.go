// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Private, opt-in CheckSources request root. NOT a replacement for the live
// CheckSources or NewTypeInfoImpl: nothing here runs unless a caller
// explicitly constructs a ScopedCheckSourcesRequest and calls
// CheckSourcesScoped. No phase is guessed: the caller declares the admissible
// phase set up front (NewScopedRequestEvidence panics on 0 or an unknown bit),
// this root reserves ONLY the TypeCheck phase it actually drives, and Seal is
// valid once every producer of every required phase has joined.
package context

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/reporting"
	contextmessages "gobra-direct/reporting/context_messages"
	"gobra-direct/util"
)

// ScopedCheckSourcesRequest is ONE request token for one verification run.
//
// It is owned by the CALLER that triggers type checking, never by a
// typeCheckJob: jobs are memoised per package on the typeCheckManager
// (AddIfAbsent / GetResultBlocking), so one job serves many requests and a
// per-job token would cross-contaminate them. The token is passed down
// explicitly and is never stored on a shared job or on a TypeInfo.
type ScopedCheckSourcesRequest struct {
	evidence *info.ScopedRequestEvidence
	// generation is the constructor-assembly identity (one pointer per
	// complete scoped constructor assembly). It is a SEPARATE identity from the
	// request: a request is per verification run, a generation is per assembly;
	// neither may stand in for the other.
	generation *info.ScopedTypeInfoGenerationID
    // Bound once by the actual package root before config, or by the
    // standalone selected Check root before any producer can report.
    statsLifetime *reporting.ScopedStatsTaskLifetime
}

// NewScopedCheckSourcesRequest reserves the request's required phases.
// `required` is the exact set the caller will run; it is validated, never defaulted.
func NewScopedCheckSourcesRequest(required info.ScopedRequestPhase, generation *info.ScopedTypeInfoGenerationID) *ScopedCheckSourcesRequest {
	if generation == nil {
		util.Violation("scoped CheckSources request requires its constructor generation")
	}
	return &ScopedCheckSourcesRequest{evidence: info.NewScopedRequestEvidence(required), generation: generation}
}

// Generation exposes the assembly identity for cache admission.
func (r *ScopedCheckSourcesRequest) Generation() *info.ScopedTypeInfoGenerationID { return r.generation }

// Evidence exposes the request token for the published owner's
// ScopedTypeCheckMessages, which reserves and drives the TypeCheck operation.
func (r *ScopedCheckSourcesRequest) Evidence() *info.ScopedRequestEvidence { return r.evidence }

// TypeCheckProducersDone is the separate real source Check drain receipt.
// It must not be treated as the main Future, a completed semantic phase,
// a deferred report-holder join or permission to Seal. The future outer
// source owner still owns actual task-finished retirement and timeout.
func (r *ScopedCheckSourcesRequest) TypeCheckProducersDone() (<-chan struct{},bool) {
    return r.evidence.TypeCheckProducersDone()
}

// The future actual outer verification owner holds the launch join
// across construction of its producer tree and real timeout waiter.
// Never substitute a result Future or deferred Stats join.
func (r *ScopedCheckSourcesRequest) BeginGobraVerificationProducerRoot() *info.ScopedRequestJoin {
    root,open:=r.evidence.BeginGobraVerificationProducerRoot()
    if !open{util.Violation("scoped outer verification producer root already begun or sealed")}
    return root
}
func (r *ScopedCheckSourcesRequest) ReserveGobraVerificationProducer() func() {
    join,open:=r.evidence.BeginGobraVerificationProducer()
    if !open{util.Violation("scoped Gobra verification producer has no open parent lifetime")}
    return join.Release
}
func (r *ScopedCheckSourcesRequest) GobraVerificationProducersDone() (<-chan struct{},bool) {
    return r.evidence.GobraVerificationProducersDone()
}

// The real package launch creates this nested source pipeline root
// before invoking its config/verification/merge continuations. Package
// result-accounting and Await.result remain outer-only, avoiding a
// circular TaskFinished wait on the mapper's own reservation.
func (r *ScopedCheckSourcesRequest) BeginGobraPipelineProducerRoot()*info.ScopedRequestJoin{
    root,open:=r.evidence.BeginGobraPipelineProducerRoot()
    if !open{util.Violation("scoped Gobra pipeline root has no open package owner or already begun")}
    return root
}
func (r *ScopedCheckSourcesRequest) ReserveGobraPipelineProducer()func(){
    join,open:=r.evidence.BeginGobraPipelineProducer()
    if !open{util.Violation("scoped Gobra pipeline has no open parent lifetime")}
    return join.Release
}
func (r *ScopedCheckSourcesRequest) GobraPipelineProducersDone()(<-chan struct{},bool){
    return r.evidence.GobraPipelineProducersDone()
}

// BindPackageRootStats is the actual selected VerifyAllPackages task
// owner: its concrete collector and package ID are assigned by the
// source package loop before verify. Bind once before configuration can
// fail or be skipped, so these paths have their own retirement token
// rather than an ordinary name-based task-finished event.
// The actual outer owner calls this synchronously before any Check
// continuation can read it; no mutable retrofit of an in-flight token.
func (r *ScopedCheckSourcesRequest) BindPackageRootStats(config frontend.Config,pkgInfo *frontend.PackageInfo){
    collector,ok:=config.Reporter.(*reporting.StatsCollector)
    if r==nil||r.statsLifetime!=nil||!ok||collector==nil||pkgInfo==nil||config.TaskName!=pkgInfo.ID(){
        util.Violation("scoped package root requires its actual collector and task identity")
    }
    r.statsLifetime=reporting.NewScopedStatsTaskLifetime(collector,config.TaskName)
}

// The standalone selected Check still binds at its own actual launch.
// A package-root request already owns its token even on later Check
// skip/failure; actual merged configuration preserves reporter/taskName.
func (r *ScopedCheckSourcesRequest) bindStatsForCheck(config frontend.Config){
    if r.statsLifetime==nil{
        r.statsLifetime=reporting.NewScopedStatsTaskLifetime(config.Reporter,config.TaskName)
        return
    }
    if !r.statsLifetime.MatchesReporter(config.Reporter,config.TaskName){
        util.Violation("scoped Check cannot replace its package Stats task lifetime")
    }
}

// Future actual outer source verification retains this request after
// Check and uses its Config copy for later encoding/backend producers.
// No later phase is run or admitted by this method.
func (r *ScopedCheckSourcesRequest) ConfigForRemainingStages(config frontend.Config) frontend.Config {
    if r==nil||r.statsLifetime==nil{
        util.Violation("scoped later stages require the actual launched request")
    }
    return config.WithScopedStatsTaskLifetime(r.statsLifetime).
        WithScopedGobraProducerJoin(r.statsLifetime,r.ReserveGobraPipelineProducer)
}

// MatchesRemainingStageConfig checks the exact source Stats task identity
// retained by this launched Check request and the paired existing producer
// binding. This does not certify the actual Program/TypeInfo operand, nor
// reserve a new producer. The future outer continuation must pass this
// request's actual Check result and hold its existing parent reservation.
func (r *ScopedCheckSourcesRequest) MatchesRemainingStageConfig(config frontend.Config) bool {
    return r!=nil&&r.statsLifetime!=nil&&config.ScopedStatsTaskLifetime()==r.statsLifetime&&
        config.ScopedGobraProducerJoin()!=nil
}

// The future actual outer source verification owner uses this message
// at its real TaskFinished branch. This does not send an event, mark any
// phase finished, wait, force retirement on timeout, or Seal the request.
func (r *ScopedCheckSourcesRequest) ScopedTaskFinishedMessage() reporting.VerificationTaskFinishedMessage {
    if r==nil||r.statsLifetime==nil {
        util.Violation("scoped task-finished requires the actual launched request")
    }
    return reporting.NewScopedVerificationTaskFinishedMessage(r.statsLifetime)
}

// Observe actual retained Stats task retirement and the admitted
// synchronous source reporter class. Only the actual outer owner after
// its source terminal/report and producer joins may use this evidence;
// no report, phase completion or Seal is triggered by the observation.
func (r *ScopedCheckSourcesRequest) SourceReportsRetired()bool{
    return r!=nil&&r.statsLifetime!=nil&&r.statsLifetime.SourceReportsRetired()
}

// Seal closes the request once and returns its admission. Call it only after
// every producer of every required phase has joined: SealAtAdmission reports
// Incomplete when any required phase is unfinished or the request was
// interrupted, TechnicalIssue when evidence was recorded, and Ready otherwise.
// It never upgrades a technical issue to a verdict and never seals twice.
func (r *ScopedCheckSourcesRequest) Seal() info.ScopedRequestDisposition {
	return r.evidence.SealAtAdmission()
}

// checkSourcesScopedFromPrecomputation is the dormant task bridge. Its
// input must be the actual sequentialPrecompute result, including the
// task identity captured there and the dependency vector computed there.
// Only the dormant scoped Context selects this bridge; ordinary compute
// still uses its original source-unbound native map.
func (j *typeCheckJob) checkSourcesScopedFromPrecomputation(request *ScopedCheckSourcesRequest, input typeCheckInput,
    dependentTypeInfo *scopedDependencyResults, generation *scopedTypeInfoGeneration,
) TypeCheckResult {
    if j==nil || input.abstractPackage==nil || input.abstractPackage!=j.abstractPackage {
        util.Violation("scoped type check requires its actual task precomputation")
    }
    provenance,known:=info.NewScopedTypeCheckTaskProvenance(input.abstractPackage,input.pkg,input.dependencies)
    if !known { util.Violation("scoped type check requires exact task dependency provenance") }
    return CheckSourcesScoped(request,input.sources,input.pkg,dependentTypeInfo,j.isMainContext,j.context.Config,generation,provenance)
}

// CheckSourcesScoped is the opt-in root. It drives the TypeCheck phase of
// `request` for ONE package on the live package graph and returns the live
// TypeCheckResult. The caller supplies the selected complete constructor
// generation, not an arbitrary typeCheck callback. Only successful imports
// reach that generation's actual rewrite/tree/cache construction path. Semantic
// diagnostics, import-error attachment and error translation are the live
// CheckSources' own (createImportError, translateTypeErrors), unchanged.
func CheckSourcesScoped(
	request *ScopedCheckSourcesRequest,
	sources []frontend.Source,
	pkg *ast.PPackage,
	dependentTypeInfo *scopedDependencyResults,
	isMainContext bool,
	config frontend.Config,
	generation *scopedTypeInfoGeneration,
	provenance *info.ScopedTypeCheckTaskProvenance,
) TypeCheckResult {
	if request == nil || generation == nil || generation.id == nil || request.Generation()!=generation.id ||
        !request.statsLifetime.MatchesReporter(config.Reporter,config.TaskName) || !provenance.MatchesOriginalPackage(pkg) {
		util.Violation("scoped CheckSources requires its request, constructor generation and actual task provenance")
	}
    // Info.scala152–165 finishes all joins and dependentResults.toMap
    // before entering typeCheck. Admit its actual retained source Map,
    // including the ordered occurrence witness, before partitioning.
    if !dependentTypeInfo.matches(provenance) {
        util.Violation("scoped type check requires its actual complete dependency map")
    }
	var messages []sourcebase.Message
	var typeInfo info.TypeInfoImpl
	isRight := false
	type failedDependent struct {
		importTarget frontend.AbstractImport
		errs []reporting.VerifierError
	}
	var failedDependents []failedDependent
    // StrictOptimizedIterableOps.partitionMap uses Iterable builders,
    // not a Map builder. Retain the exact two encounter-order sequences.
    var successful []scopedSuccessfulDependency
    if !dependentTypeInfo.values.Each(func(entry scopedDependencyMapEntry) bool {
        if res:=entry.Value;res.IsLeft {
            failedDependents=append(failedDependents,failedDependent{importTarget:entry.Key,errs:res.Left})
        } else {
            successful=append(successful,scopedSuccessfulDependency{key:entry.Key,owner:res.Right})
        }
        return true
    }) { util.Violation("scoped type check source dependency partition failed") }
    // Info.scala340–348 derives source names after partitionMap.
	names := sourceNames(sources)
	getPkg := func() *ast.PPackage { return pkg }
	if len(failedDependents) == 0 {
		// Source checkSources reaches the constructor/cache path only after
		// successful dependency partitioning. The selected generation owns
		// dependency eligibility, predicate rewrite, fresh GoTree and
		// exact factory-tree publication checks. No alternative callback.
        // Only now does Info.scala351 invoke successfulDependents.toMap.
        // Its resulting source order is the actual cache-key iteration
        // order, not necessarily the preceding partition encounter order.
        successfulDependents:=scopedSuccessfulDependencyMap(successful)
		var cacheHit bool
		typeInfo, cacheHit = generation.getTypeInfo(pkg, successfulDependents, isMainContext, config, provenance)
		if !cacheHit && config.CacheParserAndTypeChecker {
			logTrace(func() string { return "No cache hit for type info for " + pkg.Info.ID() })
		}
		// The cache-generation factory owns the exact fresh tree check. At
		// this joined boundary verify its published generation again; never
		// run the ordinary Errors path or accept an old owner.
		check, ok := typeInfo.(scopedTypeInfoConstructionCheck)
		if !ok || !check.ScopedTypeInfoReadyFor(request.Generation(), nil) {
			util.Violation("scoped TypeCheck requires a same-generation published owner")
		}
		// Pinned Info.checkSources reports a lazy debug payload BEFORE Errors.
		// Only a reporter which invokes this thunk opens a real report
		// operation; no scope is retained by the message or the TypeInfo.
		config.Reporter.Report(contextmessages.NewTypeCheckDebugMessage(names, getPkg, func() string {
			return scopedJoinedDebugTypeInfo(typeInfo, request.Evidence(), pkg)
		}))
		// The concrete owner reserves the TypeCheck operation and evaluates
		// its one retained Errors memo with the caller's request evidence.
		// Technical evidence follows the existing failed-Future path.
		messages = scopedJoinedTypeCheckMessages(typeInfo, request.Evidence())
		isRight = len(messages) == 0
	} else {
		for _, failed := range failedDependents {
			var importNode ast.PNode
			switch target := failed.importTarget.(type) {
			case frontend.BuiltInImport:
				importNode = pkg.PackageClause
			case frontend.RegularImport:
				for _, candidate := range pkg.Imports().Values() {
					if candidate.ImportPath() == target.ImportPath {
						importNode = candidate
						break
					}
				}
				if importNode == nil {
					util.Violation("could not find import node for import path " + target.ImportPath)
				}
			}
			messages = append(messages, createImportError(failed.importTarget, failed.errs, importNode)...)
		}
	}
	if !isRight {
		typeErrors := translateTypeErrors(pkg, messages)
		config.Reporter.Report(contextmessages.NewTypeCheckFailureMessage(names, pkg.PackageClause.ID.Name, getPkg, typeErrors))
		return TypeCheckResult{IsLeft: true, Left: typeErrors}
	}
	// The dormant scoped success path retains the source's six lazy
	// arguments. The public TypeInfo facade and exact foreign Stats
	// search are still incomplete; the actual owner-bound local handle
	// is consumed only by the corresponding Stats reporter.
	config.Reporter.Report(contextmessages.NewScopedTypeCheckSuccessMessage(names,config.TaskName,request.statsLifetime,
		func() reporting.DeferredStatsTaskProjection { return scopedJoinedStatsProjection(typeInfo,request) },
		getPkg,
		func() string { return scopedJoinedErasedGhostCode(typeInfo,request.Evidence(),pkg) },
		func() string { return scopedJoinedGoifiedGhostCode(typeInfo,request.Evidence(),pkg) },
	))
	return TypeCheckResult{IsLeft: false, Right: TypeCheckSuccessResult(typeInfo)}
}

