// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/Info.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// Scala's `object Info` is this package's top level: its type aliases, classes and methods
// are package-level declarations. Two parts of it are declared in the parent package
// frontend/info: GoTree and NewGoTree (type_info.go), and the TypeInfoImpl constructor seam
// (info.go).
//
// Package split: in Scala, viper.gobra.frontend.info and viper.gobra.reporting refer to each
// other: Info.scala reports errors and messages, and Message.scala carries a TypeInfo. Go
// forbids that import cycle. The orchestration of Info.scala, the only part of frontend/info
// that uses reporting, therefore lives in this package, above both frontend/info (interfaces
// TypeInfo and ExternalTypeInfo) and frontend/info/implementation.
//
// Translation notes:
//   - Either[Vector[VerifierError], X] is util.Either; EitherT[..., Future, X] is util.EitherT.
//   - Maps keyed by AbstractImport/AbstractPackage are Go maps: both are sealed families of
//     comparable value structs. Where Scala iterates such a map, this file iterates in sorted
//     key order, since Go's map order is random.
//   - LazyLogging's `logger` is log/slog with by-name messages; see the logging section.
//   - Go forbids the import cycle info -> implementation -> info that Scala has. Type-checking
//     constructs TypeInfoImpl through info.NewTypeInfoImpl, which package implementation binds
//     when it is initialized. The blank import below links it into every importer of Check.
//   - AbstractPackage.apply (PackageResolver.scala) needs the configured resolver, which Scala
//     holds in a singleton. Check, NewContext and NewCycleChecker take it as a parameter, as
//     frontend.Parse does, so that parsing and type-checking agree on the package keys.
package context

import (
	"context"
	"crypto/md5"
	"encoding/hex"
	"fmt"
	"io"
	"log/slog"
	"math"
	"math/big"
	"reflect"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
	"gobra-direct/frontend/info"
	_ "gobra-direct/frontend/info/implementation" // binds info.NewTypeInfoImpl
	"gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/reporting"
	contextmessages "gobra-direct/reporting/context_messages"
	"gobra-direct/util"
)

// TypeCheckSuccessResult mirrors `TypeInfo with ExternalTypeInfo`; the Go TypeInfo interface
// already embeds ExternalTypeInfo.
type TypeCheckSuccessResult = info.TypeInfo

// TypeCheckResult mirrors `Either[Vector[VerifierError], TypeCheckSuccessResult]`.
type TypeCheckResult = util.Either[[]reporting.VerifierError, TypeCheckSuccessResult]

// DependentTypeInfo mirrors `Map[AbstractImport, TypeCheckResult]`.
type DependentTypeInfo = map[frontend.AbstractImport]TypeCheckResult

// GetParseResult mirrors trait GetParseResult; Go types extend it by embedding.
type GetParseResult struct {
	ParseResults map[frontend.AbstractPackage]frontend.ParseSuccessResult
}

// ParseResultOf mirrors `protected def getParseResult(abstractPackage)`. It is renamed because
// an embedded GetParseResult field would hide a method of the same name.
func (g GetParseResult) ParseResultOf(abstractPackage frontend.AbstractPackage) frontend.ParseSuccessResult {
	res, ok := g.ParseResults[abstractPackage]
	util.ViolationCondition(ok, func() string {
		return fmt.Sprintf("GetParseResult: expects that %s has been parsed", abstractPackageString(abstractPackage))
	})
	return res
}

// CycleChecker checks whether cyclic import patterns exist in the results produced by the parser.
type CycleChecker struct {
	Config       frontend.Config
	ParseResults map[frontend.AbstractPackage]frontend.ParseResult
	// parserPendingPackages keeps track of the package dependencies that are currently resolved.
	// This information is used to detect cycles.
	parserPendingPackages []frontend.AbstractImport
	abstractPackageOf     func(frontend.AbstractImport) frontend.AbstractPackage
}

// abstractPackageOf mirrors `AbstractPackage(_)(config)`.
func abstractPackageOf(config frontend.Config, resolver frontend.PackageResolver) func(frontend.AbstractImport) frontend.AbstractPackage {
	resolverConfig := frontend.ResolverConfig{
		ProjectRoot: config.ProjectRoot, ModuleName: config.ModuleName,
		IncludeDirs: config.IncludeDirs, OnlyFilesWithHeader: config.OnlyFilesWithHeader,
	}
	return func(importTarget frontend.AbstractImport) frontend.AbstractPackage {
		return resolver.GetAbstractPackage(importTarget, resolverConfig)
	}
}

// NewCycleChecker mirrors `new CycleChecker(config, parseResults)`.
func NewCycleChecker(config frontend.Config, parseResults map[frontend.AbstractPackage]frontend.ParseResult, resolver frontend.PackageResolver) *CycleChecker {
	return &CycleChecker{Config: config, ParseResults: parseResults, abstractPackageOf: abstractPackageOf(config, resolver)}
}

func (c *CycleChecker) getParseResult(abstractPackage frontend.AbstractPackage) frontend.ParseResult {
	res, ok := c.ParseResults[abstractPackage]
	util.ViolationCondition(ok, func() string {
		return fmt.Sprintf("GetParseResult: expects that %s has been parsed", abstractPackageString(abstractPackage))
	})
	return res
}

// Check mirrors `check(abstractPackage)`.
func (c *CycleChecker) Check(abstractPackage frontend.AbstractPackage) util.Either[[]reporting.VerifierError, map[frontend.AbstractPackage]frontend.ParseSuccessResult] {
	type result = util.Either[[]reporting.VerifierError, map[frontend.AbstractPackage]frontend.ParseSuccessResult]
	parseResult := c.getParseResult(abstractPackage)
	if parseResult.IsLeft {
		return result{IsLeft: true, Left: parserErrorsAsVerifierErrors(parseResult.Left)}
	}
	pkg := parseResult.Right.Package
	failed := false
	var flattened []reporting.VerifierError
	for _, importNode := range pkg.Imports().Values() {
		errs, ok := c.getImportErrors(frontend.RegularImport{ImportPath: importNode.ImportPath()})
		if !ok {
			failed = true
			msgs := c.createImportError(importNode, errs)
			flattened = append(flattened, translateTypeErrors(pkg, msgs)...)
		}
	}
	if failed {
		return result{IsLeft: true, Left: flattened}
	}
	successParseResults := make(map[frontend.AbstractPackage]frontend.ParseSuccessResult, len(c.ParseResults))
	for key, res := range c.ParseResults {
		if !res.IsLeft {
			successParseResults[key] = res.Right
		}
	}
	return result{Right: successParseResults}
}

// getImportErrors returns all parser errors and cyclic errors transitively found in imported
// packages. Scala's Either[Vector[VerifierError], Unit] is (errors, isRight).
func (c *CycleChecker) getImportErrors(importTarget frontend.AbstractImport) ([]reporting.VerifierError, bool) {
	c.parserPendingPackages = append(c.parserPendingPackages, importTarget)
	abstractPackage := c.abstractPackageOf(importTarget)
	errs, ok := c.getImportErrorsOf(importTarget, abstractPackage)
	remaining := make([]frontend.AbstractImport, 0, len(c.parserPendingPackages))
	for _, pending := range c.parserPendingPackages {
		if pending != importTarget {
			remaining = append(remaining, pending)
		}
	}
	c.parserPendingPackages = remaining
	return errs, ok
}

// getImportErrorsOf is the for-comprehension `res` in getImportErrors.
func (c *CycleChecker) getImportErrorsOf(importTarget frontend.AbstractImport, abstractPackage frontend.AbstractPackage) ([]reporting.VerifierError, bool) {
	parseResult := c.getParseResult(abstractPackage)
	if parseResult.IsLeft {
		return parserErrorsAsVerifierErrors(parseResult.Left), false
	}
	pkg := parseResult.Right.Package
	failed := false
	var flattened []reporting.VerifierError
	for _, importNode := range pkg.Imports().Values() {
		directlyImportedTarget := frontend.RegularImport{ImportPath: importNode.ImportPath()}
		if c.isPending(directlyImportedTarget) {
			// package cycle detected
			importNodeStart := optPositionString(pkg.Positions.Positions.GetStart(importNode))
			pending := make([]string, len(c.parserPendingPackages))
			for i, p := range c.parserPendingPackages {
				pending[i] = p.String()
			}
			msg := fmt.Sprintf("Package '%s' is part of the following import cycle that involves the import %s%s: [%s]",
				importTarget, importNode, importNodeStart, strings.Join(pending, ", "))
			failed = true
			flattened = append(flattened, reporting.NewCyclicImportError(
				fmt.Sprintf("Cyclic package import detected starting with package '%s'", msg)))
		} else if errs, ok := c.getImportErrors(directlyImportedTarget); !ok {
			failed = true
			flattened = append(flattened, errs...)
		}
	}
	return flattened, !failed
}

func (c *CycleChecker) isPending(target frontend.AbstractImport) bool {
	for _, pending := range c.parserPendingPackages {
		if pending == target {
			return true
		}
	}
	return false
}

func (c *CycleChecker) createImportError(importNode ast.PImport, errorsInImportedPackage []reporting.VerifierError) []sourcebase.Message {
	var cyclicErrors []*reporting.CyclicImportError
	var nonCyclicErrors []reporting.VerifierError
	for _, err := range errorsInImportedPackage {
		if cyclicErr, ok := err.(*reporting.CyclicImportError); ok {
			cyclicErrors = append(cyclicErrors, cyclicErr)
		} else {
			nonCyclicErrors = append(nonCyclicErrors, err)
		}
	}
	if len(cyclicErrors) == 0 {
		messages := make([]string, len(nonCyclicErrors))
		for i, err := range nonCyclicErrors {
			messages[i] = err.Message()
		}
		return sourcebase.ErrorMessage(importNode,
			fmt.Sprintf("Package contains %d error(s): %s", len(nonCyclicErrors), strings.Join(messages, ", ")), true)
	}
	var out []sourcebase.Message
	for _, cycle := range cyclicErrors {
		out = append(out, sourcebase.ErrorMessage(importNode, cycle.Message(), true)...)
	}
	return out
}

// typeCheckInput is the job precomputation tuple `(Vector[Source], PPackage, Vector[AbstractImport])`.
type typeCheckInput struct {
	// Actual task identity beside its source dependency vector; no scoped
	// owner is created by ordinary precomputation.
	abstractPackage frontend.AbstractPackage
	sources      []frontend.Source
	pkg          *ast.PPackage
	dependencies []frontend.AbstractImport
}

// Context mirrors class Context. All TypeInfo instances share a single context instance.
// Therefore, package management is centralized.
type Context struct {
	GetParseResult
	Config              frontend.Config
	typeCheckManager    *util.TaskManager[frontend.AbstractPackage, typeCheckInput, TypeCheckResult]
	TypeCheckDurationMs atomic.Int64
	abstractPackageOf   func(frontend.AbstractImport) frontend.AbstractPackage
    // Only the dormant explicit Check path installs this before scheduling
    // any job. One Context is created per source Check, never shared across
    // independent Verify invocations or stored in a TypeInfo cache entry.
    scopedTask *scopedContextTask
}

// A private selected constructor generation and the calling verification's
// request, carried through the actual source dependency graph. Each job
// invokes its own synchronous attribution operations on this same request.
type scopedContextTask struct {
    request *ScopedCheckSourcesRequest
    generation *scopedTypeInfoGeneration
}

// NewContext mirrors `new Context(config, parseResults)(executor)`.
func NewContext(config frontend.Config, parseResults map[frontend.AbstractPackage]frontend.ParseSuccessResult, executor util.GobraExecutionContext, resolver frontend.PackageResolver) *Context {
    return newContextWithScopedTask(config,parseResults,executor,resolver,nil)
}

// The actual source Context has one task manager. Bind observation to its
// selected request before it can schedule any dependency; ordinary Check
// and the distinct parser manager retain their original constructors.
func newContextWithScopedTask(config frontend.Config,parseResults map[frontend.AbstractPackage]frontend.ParseSuccessResult,executor util.GobraExecutionContext,resolver frontend.PackageResolver,task *scopedContextTask) *Context {
    var manager *util.TaskManager[frontend.AbstractPackage,typeCheckInput,TypeCheckResult]
    if task==nil {
        manager=util.NewTaskManager[frontend.AbstractPackage,typeCheckInput,TypeCheckResult](config.ParseAndTypeCheckMode,executor)
    } else {
        manager=util.NewTaskManagerWithProducerJoin[frontend.AbstractPackage,typeCheckInput,TypeCheckResult](config.ParseAndTypeCheckMode,executor,task.reserveProducerJoin)
    }
    return &Context{
        GetParseResult:GetParseResult{ParseResults:parseResults},
        Config:config,typeCheckManager:manager,abstractPackageOf:abstractPackageOf(config,resolver),scopedTask:task,
    }
}

// Source scheduling lifetime observation, not a phase operation or a
// producer result. Reserving before enqueue prevents a not-yet-started
// producer from being mistaken for an absent producer.
func (t *scopedContextTask) reserveProducerJoin() func() {
    join,open:=t.request.Evidence().BeginTypeCheckProducer()
    if !open {util.Violation("scoped TypeCheck producer has no open parent lifetime")}
    return join.Release
}

// typeCheckJob creates type-check jobs for all packages imported by the specified package as
// part of the sequential pre-computations.
// Then, the parse result is retrieved for the specified package and this result is type-checked.
// To enable lazy processing and type-checking, this job provides the type-check result as a
// closure. While the result is eagerly computed in `Sequential` and `Parallel` modes, the result
// is lazily computed on the first closure call in `Lazy` mode.
type typeCheckJob struct {
	context         *Context
	abstractPackage frontend.AbstractPackage
	isMainContext   bool
}

// newTypeCheckJob mirrors `TypeCheckJob(abstractPackage, isMainContext)`. util.Job takes the
// two overridden methods as functions.
func (c *Context) newTypeCheckJob(abstractPackage frontend.AbstractPackage, isMainContext bool) *util.Job[typeCheckInput, TypeCheckResult] {
	job := &typeCheckJob{context: c, abstractPackage: abstractPackage, isMainContext: isMainContext}
	return util.NewJob(job.sequentialPrecompute, job.compute)
}

func (j *typeCheckJob) String() string {
	return "TypeCheckJob for " + abstractPackageString(j.abstractPackage)
}

func (j *typeCheckJob) sequentialPrecompute() typeCheckInput {
	parseResult := j.context.ParseResultOf(j.abstractPackage)
	var dependencies []frontend.AbstractImport
	if isBuiltIn := j.abstractPackage == (frontend.BuiltInPackage{}); !isBuiltIn {
		dependencies = append(dependencies, frontend.BuiltInImport{})
	}
	for _, importNode := range parseResult.Package.Imports().Values() {
		dependencies = append(dependencies, frontend.RegularImport{ImportPath: importNode.ImportPath()})
	}
	// schedule type-checking of dependent packages:
	for _, importTarget := range dependencies {
		dependentPackage := j.context.abstractPackageOf(importTarget)
		job := j.context.newTypeCheckJob(dependentPackage, false)
		j.context.typeCheckManager.AddIfAbsent(dependentPackage, job)
	}
	return typeCheckInput{abstractPackage: j.abstractPackage, sources: parseResult.Sources, pkg: parseResult.Package, dependencies: dependencies}
}

func (j *typeCheckJob) compute(precomputationResult typeCheckInput) TypeCheckResult {
    var dependentResults DependentTypeInfo
    var occurrences []scopedJoinedDependencyOccurrence
    if j.context.scopedTask==nil {
        dependentResults=make(DependentTypeInfo,len(precomputationResult.dependencies))
    } else {
        occurrences=make([]scopedJoinedDependencyOccurrence,0,len(precomputationResult.dependencies))
    }
	for _, importTarget := range precomputationResult.dependencies {
		dependentPackage := j.context.abstractPackageOf(importTarget)
        result:=j.context.typeCheckManager.GetResultBlocking(dependentPackage)
        if j.context.scopedTask==nil {
            dependentResults[importTarget]=result
        } else {
            // Preserve every actual joined occurrence, including repeated
            // keys. Source dependentResults.map completes before toMap.
            occurrences=append(occurrences,scopedJoinedDependencyOccurrence{key:importTarget,result:result})
        }
	}
	typeCheckMode := j.context.Config.ParseAndTypeCheckMode
	if typeCheckMode == util.Lazy {
		logInfo(func() string {
			return "Lazy type-checking is no longer supported, and, thus, is performed sequentially"
		})
		typeCheckMode = util.Sequential
	}
	switch typeCheckMode {
	case util.Sequential, util.Parallel:
        if j.context.scopedTask!=nil {
            sourceResults:=newScopedDependencyResults(precomputationResult.dependencies,occurrences)
            return j.typeCheck(precomputationResult,nil,sourceResults,false)
        }
		return j.typeCheck(precomputationResult, dependentResults, nil, false)
	default:
		util.Violation("lazy type-checking is no longer supported")
		return TypeCheckResult{}
	}
}

func (j *typeCheckJob) typeCheck(input typeCheckInput, dependentTypeInfo DependentTypeInfo, sourceResults *scopedDependencyResults, isLazy bool) TypeCheckResult {
    pkg:=input.pkg
	startMs := time.Now().UnixMilli()
	logTrace(func() string { return "start type-checking " + pkg.Info.ID() })
    var res TypeCheckResult
    if task:=j.context.scopedTask;task!=nil {
        // Existing source job has already obtained every actual dependency
        // result. Carry its actual precomputation and selected generation
        // through the proven immutable task provenance bridge.
        res=j.checkSourcesScopedFromPrecomputation(task.request,input,sourceResults,task.generation)
    } else {
        res=CheckSources(input.sources,pkg,dependentTypeInfo,j.isMainContext,j.context.Config)
    }
	logTrace(func() string {
		durationS := formatSeconds(time.Now().UnixMilli() - startMs)
		nodes := "_"
		if !res.IsLeft {
			nodes = fmt.Sprint(len(res.Right.Tree().Nodes()))
		}
		return fmt.Sprintf("type-checking %s done (took %ss with %s nodes)", pkg.Info.ID(), durationS, nodes)
	})
	duration := &j.context.TypeCheckDurationMs
	if isLazy {
		for {
			prev := duration.Load()
			if duration.CompareAndSwap(prev, max(prev, time.Now().UnixMilli()-startMs)) {
				break
			}
		}
	} else {
		duration.Add(time.Now().UnixMilli() - startMs)
	}
	return res
}

// TypeCheck mirrors `typeCheck(pkg): Future[TypeCheckResult]`.
func (c *Context) TypeCheck(pkg frontend.AbstractPackage) *util.Future[TypeCheckResult] {
	c.typeCheckManager.AddIfAbsent(pkg, c.newTypeCheckJob(pkg, true))
	return c.typeCheckManager.GetResult(pkg)
}

// Check mirrors `check(config, abstractPackage, parseResults)(executor)`. The steps after the
// parse-result lookup run on the executor, as the continuations of Scala's EitherT over Future
// do; a panic in them fails the future.
func Check(config frontend.Config, abstractPackage frontend.AbstractPackage, parseResults map[frontend.AbstractPackage]frontend.ParseResult, executor util.GobraExecutionContext, resolver frontend.PackageResolver) util.EitherT[[]reporting.VerifierError, info.TypeInfo] {
    return checkWithScopedContext(config,abstractPackage,parseResults,executor,resolver,nil)
}

// Dormant source Check entry for an explicitly selected complete scoped
// constructor generation. No public factory or verification stage calls it
// yet. The actual source parser/cycle/error/future/duration paths below are
// shared unchanged, not replaced by a callback or a separate job manager.
// Returning the main type-check future does NOT assert that every scheduled
// producer joined, especially on dependency failure; the outer verifier must
// still prove all phase and reporter joins before retirement/Seal.
func checkScoped(config frontend.Config, abstractPackage frontend.AbstractPackage,
    parseResults map[frontend.AbstractPackage]frontend.ParseResult, executor util.GobraExecutionContext,
    resolver frontend.PackageResolver, request *ScopedCheckSourcesRequest, generation *scopedTypeInfoGeneration,
) util.EitherT[[]reporting.VerifierError, info.TypeInfo] {
    if request==nil||generation==nil||generation.factory==nil||generation.id==nil||request.Generation()!=generation.id {
        util.Violation("scoped Check requires its explicit request and constructor generation")
    }
    // The entry itself holds the launch reservation through its exact
    // synchronous lifetime. Every nested actual producer already reserves
    // before submission or go; returned main Future is unchanged.
    launch,open:=request.Evidence().BeginTypeCheckProducerRoot()
    if !open{util.Violation("scoped TypeCheck producer root already begun or sealed")}
    defer launch.Release()
    // Bind the exact existing reporter and source taskName once before
    // any package job consumes a lazy success holder. An actual outer
    // package root already owns the matching token; never replace it.
    request.bindStatsForCheck(config)
    return checkWithScopedContext(config,abstractPackage,parseResults,executor,resolver,
        &scopedContextTask{request:request,generation:generation})
}

func checkWithScopedContext(config frontend.Config, abstractPackage frontend.AbstractPackage,
    parseResults map[frontend.AbstractPackage]frontend.ParseResult, executor util.GobraExecutionContext,
    resolver frontend.PackageResolver, task *scopedContextTask,
) util.EitherT[[]reporting.VerifierError, info.TypeInfo] {
	// check whether parsing of this package was successful:
	parseResult, ok := parseResults[abstractPackage]
	if !ok {
		// `parseResults(abstractPackage)` on an absent key:
		panic("key not found: " + abstractPackageString(abstractPackage))
	}
	if parseResult.IsLeft {
		return util.LeftEitherT[[]reporting.VerifierError, info.TypeInfo](parserErrorsAsVerifierErrors(parseResult.Left))
	}

	out := util.NewFuture[TypeCheckResult]()
	failOnPanic := func() {
		if failure := recover(); failure != nil {
			out.Complete(util.FutureValue[TypeCheckResult]{Failure: failure})
		}
	}
    var reserve func()func()
    if task!=nil {reserve=task.reserveProducerJoin}
    util.SubmitJoinedTaskProducer(executor,reserve,func() {
		defer failOnPanic()
		// check whether there are any import cycles:
		cycleResult := NewCycleChecker(config, parseResults, resolver).Check(abstractPackage)
		if cycleResult.IsLeft {
			pkg := parseResult.Right.Package
			config.Reporter.Report(contextmessages.NewTypeCheckFailureMessage(sourceNames(parseResult.Right.Sources),
				pkg.PackageClause.ID.Name, func() *ast.PPackage { return pkg }, cycleResult.Left))
			out.Complete(util.FutureValue[TypeCheckResult]{Result: TypeCheckResult{IsLeft: true, Left: cycleResult.Left}})
			return
		}
		typeCheckingStartMs := time.Now().UnixMilli()
        // Select the request while allocating the actual source task
        // manager, before scheduling the main or dependent jobs.
        context:=newContextWithScopedTask(config,cycleResult.Right,executor,resolver,task)
		typeInfo := util.MapFutureWithProducerJoin(executor, context.TypeCheck(abstractPackage), func(res TypeCheckResult) TypeCheckResult {
			if !res.IsLeft {
				logTypeCheckDurations(config, context, typeCheckingStartMs)
			}
			return res
		},reserve)
		// The actual native result-transfer waiter is also a producer.
		// Main future completion may precede its return and the mapper's
		// return. Keep both reservations until their real bodies exit.
		util.StartJoinedTaskProducer(reserve,func() {
			defer failOnPanic()
			out.Complete(util.FutureValue[TypeCheckResult]{Result: typeInfo.Await()})
		})
	})
	return util.EitherT[[]reporting.VerifierError, info.TypeInfo]{Value: out}
}

// logTypeCheckDurations is the pair of `logger.debug` steps at the end of `check`.
func logTypeCheckDurations(config frontend.Config, context *Context, typeCheckingStartMs int64) {
	logDebug(func() string {
		return fmt.Sprintf("type-checking done, took %ss (in mode %s)",
			formatSeconds(time.Now().UnixMilli()-typeCheckingStartMs), taskManagerModeString(config.ParseAndTypeCheckMode))
	})
	logDebug(func() string {
		totalMs := time.Now().UnixMilli() - typeCheckingStartMs
		sumMs := context.TypeCheckDurationMs.Load()
		overheadMs := totalMs - sumMs
		return fmt.Sprintf("type-checking individual packages took %ss. Overhead for tasks is thus %ss (%d%%)",
			formatSeconds(sumMs), formatSeconds(overheadMs), scalaFloatToInt(100*float32(overheadMs)/float32(totalMs)))
	})
}

// rewritePredConstructors resolves the parser's deliberate ambiguity between composite literals
// and predicate constructors: turns each `PCompositeLitOrPredConstructor` emitted by the parser
// into either a `PCompositeLit` or a `PPredConstructor`, depending on whether its name resolves
// to a predicate.
//
// Runs once per package, just before the package's `TypeInfoImpl` is constructed. By that
// point all imported packages have been type-checked (Gobra processes packages in
// dependency order), so we have access to:
//   - the current package's top-level `pred` declarations,
//   - the import qualifiers visible in each file (imports are file-scoped), and
//   - each imported package's exported function-predicate names (via `dependentTypeInfo`).
//
// The fpredicate-only restriction on the imported side avoids spurious rewrites of
// `pkg.T{...}` when `T` happens to share its name with a method predicate of some imported
// type: imported method predicates aren't reachable as `pkg.id`, so they don't compete with
// the type-name interpretation here.
func rewritePredConstructors(pkg *ast.PPackage, deps map[frontend.AbstractImport]info.ExternalTypeInfo) *ast.PPackage {
	// Tracked separately: the rewriter consults a different bucket per syntactic form
	// (`IDENT{...}` vs `qual.id{...}`).
	localFPredicateNames := make(map[string]struct{})
	localMPredicateNames := make(map[string]struct{})

	// Local ADT type -> clause names, so the rewriter keeps `X.A{...}` an ADT literal even when
	// clause `A` collides with an mpredicate name (legal: clauses and mpredicates live in
	// different namespaces). ADTs are ghost, so unwrap `PExplicitGhostMember` too.
	localAdtClauses := make(map[string]map[string]struct{})
	addAdtClauses := func(member ast.PMember) {
		typeDef, ok := member.(*ast.PTypeDef)
		if !ok {
			return
		}
		adt, ok := typeDef.Right.(*ast.PAdtType)
		if !ok {
			return
		}
		clauses := make(map[string]struct{}, adt.Clauses.Len())
		for _, clause := range adt.Clauses.Values() {
			clauses[clause.Id.Name] = struct{}{}
		}
		localAdtClauses[typeDef.Left.Name] = clauses
	}

	for _, program := range pkg.Programs.Values() {
		for _, member := range program.Declarations.Values() {
			switch d := member.(type) {
			case *ast.PFPredicateDecl:
				localFPredicateNames[d.Id.Name] = struct{}{}
			case *ast.PMPredicateDecl:
				localMPredicateNames[d.Id.Name] = struct{}{}
			case *ast.PExplicitGhostMember:
				addAdtClauses(d.Actual)
			default:
				addAdtClauses(member)
			}
		}
	}

	// Per-file (per-program) map: import qualifier -> *function*-predicate names declared at the
	// top level of the imported package. Computed per program because imports are file-scoped: a
	// qualifier imported in one file of the package is not in scope in another. Method predicates
	// are omitted (they attach to types and so aren't reachable as `qualifier.id`).
	importedFPredicatesFor := func(prog *ast.PProgram) map[string]map[string]struct{} {
		out := make(map[string]map[string]struct{})
		for _, importNode := range prog.Imports.Values() {
			switch pi := importNode.(type) {
			case *ast.PExplicitQualifiedImport:
				names := make(map[string]struct{})
				if extInfo, ok := deps[frontend.RegularImport{ImportPath: pi.ImportPath()}]; ok {
					if ti, ok := extInfo.GetTypeInfo().(info.TypeInfoImpl); ok {
						for _, importedProg := range ti.Tree().Root().(*ast.PPackage).Programs.Values() {
							for _, member := range importedProg.Declarations.Values() {
								if d, ok := member.(*ast.PFPredicateDecl); ok {
									names[d.Id.Name] = struct{}{}
								}
							}
						}
					}
				}
				out[pi.Qualifier.GetName()] = names
			case ast.PQualifiedImport:
				// implicitly qualified imports should have already been resolved to explicit one by
				// the parser's `ImportPostprocessor`. Thus, any non-explicit, qualified imports are
				// unexpected:
				util.Violation(fmt.Sprintf("unexpected qualified by non-explicit import left in the Parse AST %s", pi))
			}
		}
		return out
	}

	return frontend.RewritePredicateConstructors(
		pkg,
		localFPredicateNames,
		localMPredicateNames,
		importedFPredicatesFor,
		func(typeName, clauseName string) bool {
			_, ok := localAdtClauses[typeName][clauseName]
			return ok
		},
		pkg.Positions.Positions,
	)
}

// typeInfoCacheEntry is one ConcurrentHashMap binding. Its lock gives computeIfAbsent's
// guarantee that a key is computed at most once; a computation that panics leaves no value.
type typeInfoCacheEntry struct {
	mu   sync.Mutex
	info info.TypeInfoImpl
}

// typeInfoCache mirrors `ConcurrentMap[TypeInfoCacheKey, TypeInfoImpl]`; keys are strings and
// values are *typeInfoCacheEntry.
var typeInfoCache sync.Map

// getCacheKey mirrors `getCacheKey`. Scala concatenates 32-bit hash codes. Here the components
// are rendered in full, which distinguishes at least as much:
//   - PPackage is a case class, so its contents are used, see writePackageKey.
//   - TypeInfoImpl has the JVM's identity hashCode, so its address is used. An address cannot be
//     reused while a key containing it is cached, since the cached TypeInfoImpl retains its
//     dependentTypeInfo.
//   - AbstractImport and TypeBounds are case classes, so their contents are used.
func getCacheKey(pkg *ast.PPackage, dependentTypeInfo map[frontend.AbstractImport]info.ExternalTypeInfo, isMainContext bool, config frontend.Config) string {
	// the cache key only depends on config's `typeBounds`, `int32bit`, and `enableLazyImport`
	digest := md5.New()
	writePackageKey(digest, reflect.ValueOf(pkg))
	// the computed key must be deterministic!
	dependentKeys := make([]string, 0, len(dependentTypeInfo))
	for importTarget, dependentInfo := range dependentTypeInfo {
		dependentKeys = append(dependentKeys, importKey(importTarget)+fmt.Sprintf("%p", dependentInfo))
	}
	sort.Strings(dependentKeys)
	isMainContextKey := "0"
	if isMainContext {
		isMainContextKey = "1"
	}
	configKey := fmt.Sprint(config.TypeBounds())
	if config.Int32bit {
		configKey += "1"
	} else {
		configKey += "0"
	}

	io.WriteString(digest, strings.Join(dependentKeys, "")+isMainContextKey+configKey)
	// convert the digest to a hex string representation such that we get equality on the key while performing cache lookups
	return hex.EncodeToString(digest.Sum(nil))
}

var frontendASTPackage = reflect.TypeOf(ast.PPackage{}).PkgPath()

// writePackageKey renders a term of the parse AST such that two terms have the same rendering iff
// they are equal in Scala. Pointer identity of the package would be too fine: the parser's
// postprocessors rebuild a cached package on every run, and the rebuilt package equals the previous
// one. AST nodes and AstOption, AstEither and AstPair are case classes, whose elements are the
// exported fields. PositionManager is an ordinary class and is compared by reference; a cached
// TypeInfoImpl retains its package's manager, so the address cannot be reused.
func writePackageKey(w io.Writer, v reflect.Value) {
	switch v.Kind() {
	case reflect.Invalid:
		io.WriteString(w, "null;")
		return
	case reflect.Interface:
		writePackageKey(w, v.Elem())
		return
	case reflect.Slice:
		fmt.Fprintf(w, "Vector(%d:", v.Len())
		for i := 0; i < v.Len(); i++ {
			writePackageKey(w, v.Index(i))
		}
		io.WriteString(w, ")")
		return
	case reflect.Pointer:
		if v.IsNil() {
			io.WriteString(w, "null;")
			return
		}
	}
	switch x := v.Interface().(type) {
	case ast.SourceClosureSpecParamsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceResultOutsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceStatementVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceLoopInvariantsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceFunctionSpecClausesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceFunctionSpecMeasuresVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceFunctionSpecAnnotationsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceTypeSwitchCaseLeftVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceAdtClausesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceStructEmbeddedVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceFieldDeclsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceAdtFieldGroupsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceBackendAnnotationValuesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceAddressabilityVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceStructClausesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceAssigneeVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourcePkgInvariantsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceFriendPkgDeclsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceProgramDeclarationsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceProgramImportsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourcePackageProgramsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceUnkLikeIdVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceIdnUnkVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceMeasureTupleVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourcePredArgsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceBoundVariablesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceMatchStmtClausesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceDomainFunctionsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceDomainAxiomsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceInterfaceEmbeddedVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceInterfaceMethodSpecsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceInterfacePredSpecsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourcePredTypeArgsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceMatchExpClausesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceMatchExpDefaultsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceMatchExpCasesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceIfClausesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceDefLikeIDsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceSelectDfltVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceSelectShortRecvVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceSelectAssRecvVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceSelectRecvVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceSelectSendVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceSwitchDefaultBlocksVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceTypeSwitchCasesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceExprSwitchCasesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceMethodImplementationProofsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceImplementationProofAliasesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceConstSpecsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceGhostCollectionUpdateClausesVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceMatchPatternVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceTriggerListVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceTriggerExpressionsVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceShareableParametersVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceImportPresVector:
        writePackageKey(w,reflect.ValueOf(x.Values()))
        return
    case ast.SourceAstOption[*ast.PLabelUse]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		// Preserve the existing structural cache-key encoding of this source
		// Some product. Its occurrence pointer is not a case-class field.
		io.WriteString(w,reflect.TypeFor[ast.AstOption[*ast.PLabelUse]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[ast.PCompositeKey]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[ast.PCompositeKey]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[ast.PSimpleStmt]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[ast.PSimpleStmt]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[*ast.PBlock]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[*ast.PBlock]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[ast.PStatement]:
		// Admit only the actual covariant view domain, not arbitrary
		// independently constructed statement Options.
		ast.SourceAstNodeOptionProduct(x)
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[ast.PStatement]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[*ast.PIdnDef]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[*ast.PIdnDef]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[*ast.PClosureSpecInstance]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[*ast.PClosureSpecInstance]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[ast.PType]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[ast.PType]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[ast.PTerminationMeasure]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[ast.PTerminationMeasure]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[ast.PExpression]:
		if x.IsEmpty() { io.WriteString(w,"None;"); return }
		io.WriteString(w,reflect.TypeFor[ast.AstOption[ast.PExpression]]().Name()+"(")
		writePackageKey(w,reflect.ValueOf(x.Get()))
		writePackageKey(w,reflect.ValueOf(true))
		io.WriteString(w,")")
		return
	case ast.SourceAstOption[*ast.SourceBodyPair]:
        if x.IsEmpty() { io.WriteString(w,"None;"); return }
        io.WriteString(w,reflect.TypeFor[ast.AstOption[ast.AstPair[*ast.PBodyParameterInfo,*ast.PBlock]]]().Name()+"(")
        writePackageKey(w,reflect.ValueOf(x.Get()))
        writePackageKey(w,reflect.ValueOf(true))
        io.WriteString(w,")")
        return
    case *ast.SourceBodyPair:
        io.WriteString(w,reflect.TypeFor[ast.AstPair[*ast.PBodyParameterInfo,*ast.PBlock]]().Name()+"(")
        writePackageKey(w,reflect.ValueOf(x.First()))
        writePackageKey(w,reflect.ValueOf(x.Second()))
        io.WriteString(w,")")
        return
    case *ast.PositionManager:
		fmt.Fprintf(w, "PositionManager@%p;", x)
		return
	case *frontend.PackageInfo:
		fmt.Fprintf(w, "PackageInfo(%q);", x.ID()) // equality is by id
		return
	case *big.Int:
		fmt.Fprintf(w, "%s;", x)
		return
	case *big.Float:
		fmt.Fprintf(w, "%s;", x.Text('p', 0))
		return
	case util.GoString:
		fmt.Fprintf(w, "GoString(%q);", x.Bytes())
		return
	}
	if v.Kind() == reflect.Pointer {
		v = v.Elem()
	}
	switch v.Kind() {
	case reflect.Struct:
		t := v.Type()
		if t.PkgPath() != frontendASTPackage {
			break
		}
		if strings.HasPrefix(t.Name(), "AstOption[") && !v.FieldByName("Defined").Bool() {
			io.WriteString(w, "None;")
			return
		}
		io.WriteString(w, t.Name()+"(")
		for i := 0; i < t.NumField(); i++ {
			if t.Field(i).IsExported() {
				writePackageKey(w, v.Field(i))
			}
		}
		io.WriteString(w, ")")
		return
	case reflect.String:
		fmt.Fprintf(w, "%q;", v.String())
		return
	case reflect.Bool, reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		fmt.Fprintf(w, "%v;", v.Interface())
		return
	}
	// A new kind of AST field must be added above rather than be left out of the key.
	util.Violation(fmt.Sprintf("cannot compute a cache key for a term of type %s", v.Type()))
}

// FlushCache mirrors `flushCache()`.
func FlushCache() { typeInfoCache.Clear() }

// CheckSources mirrors `checkSources(sources, pkg, dependentTypeInfo, isMainContext = false)(config)`.
func CheckSources(sources []frontend.Source, pkg *ast.PPackage, dependentTypeInfo DependentTypeInfo, isMainContext bool, config frontend.Config) TypeCheckResult {
	cacheHit := true
	getTypeInfo := func(dependentTypeInfo map[frontend.AbstractImport]info.ExternalTypeInfo) info.TypeInfoImpl {
		cacheHit = false
		// Resolve `name { args }` composite-literal-vs-predicate-constructor ambiguity now that
		// we know the current package's predicates and (from `dependentTypeInfo`) those of every
		// imported package -- see rewritePredConstructors.
		rewrittenPkg := rewritePredConstructors(pkg, dependentTypeInfo)
		tree := info.NewGoTree(rewrittenPkg)
		util.ViolationCondition(info.NewTypeInfoImpl != nil, func() string {
			return "the TypeInfoImpl constructor has not been bound by package implementation"
		})
		return info.NewTypeInfoImpl(tree, dependentTypeInfo, isMainContext, config)
	}

	getTypeInfoCached := func(dependentTypeInfo map[frontend.AbstractImport]info.ExternalTypeInfo) info.TypeInfoImpl {
		value, _ := typeInfoCache.LoadOrStore(getCacheKey(pkg, dependentTypeInfo, isMainContext, config), &typeInfoCacheEntry{})
		entry := value.(*typeInfoCacheEntry)
		entry.mu.Lock()
		defer entry.mu.Unlock()
		if entry.info == nil {
			entry.info = getTypeInfo(dependentTypeInfo)
		}
		return entry.info
	}

	// we type-check this package only if all imported packages got type-checked successfully
	type failedDependent struct {
		importTarget frontend.AbstractImport
		errs         []reporting.VerifierError
	}
	var failedDependents []failedDependent
	successfulDependents := make(map[frontend.AbstractImport]info.ExternalTypeInfo, len(dependentTypeInfo))
	for _, importTarget := range sortedImports(dependentTypeInfo) {
		if res := dependentTypeInfo[importTarget]; res.IsLeft {
			failedDependents = append(failedDependents, failedDependent{importTarget: importTarget, errs: res.Left})
		} else {
			successfulDependents[importTarget] = res.Right
		}
	}

	names := sourceNames(sources)
	startTimeMs := time.Now().UnixMilli()
	getPkg := func() *ast.PPackage { return pkg }
	// `messagesOrInfo` is Right(typeInfo) iff isRight, and Left(messages) otherwise.
	var messages []sourcebase.Message
	var typeInfo info.TypeInfoImpl
	isRight := false
	if len(failedDependents) == 0 {
		checkFn := getTypeInfo
		if config.CacheParserAndTypeChecker {
			checkFn = getTypeInfoCached
		}
		typeInfo = checkFn(successfulDependents)
		if !cacheHit && config.CacheParserAndTypeChecker {
			logTrace(func() string { return "No cache hit for type info for " + pkg.Info.ID() })
		}

		config.Reporter.Report(contextmessages.NewTypeCheckDebugMessage(names, getPkg, func() string { return getDebugInfo(pkg, typeInfo) }))

		messages = typeInfo.Errors()
		if observation, ok := typeInfo.(info.TypeCheckInfrastructureStatus); ok {
			if blocked := observation.TypeCheckInfrastructureFailure(); blocked != nil {
				// The type-check Job already transfers typed panics through its
				// failed Future. Do not translate this into a VerifierError.
				panic(blocked)
			}
		}
		isRight = len(messages) == 0
	} else {
		for _, failed := range failedDependents {
			var importNode ast.PNode
			switch target := failed.importTarget.(type) {
			case frontend.BuiltInImport:
				// since built-in imports by definition do not have a corresponding import clause, we simply pick
				// one of the package clauses to attach the error to:
				importNode = pkg.PackageClause
			case frontend.RegularImport:
				// a package might import `importTarget` multiple times, e.g., in every file of the package
				// we (randomly) pick on of the import nodes to report the error to avoid reporting `errs` multiple times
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

	logTrace(func() string {
		return fmt.Sprintf("computing errors for %s done, took %ss", pkg.Info.ID(), formatSeconds(time.Now().UnixMilli()-startTimeMs))
	})

	if !isRight {
		// the type checker sometimes produces duplicate errors, which we remove here (e.g., when type checking
		// a program with duplicate identifiers such as `globals/globals-type-fail04.gobra`).
		// duplicate removal should happen after translation so that the error position is correctly
		// taken into account for the equality check.
		// issue #857 keeps track that we should eventually get rid of `distinct` here.
		typeErrors := translateTypeErrors(pkg, messages)
		config.Reporter.Report(contextmessages.NewTypeCheckFailureMessage(names, pkg.PackageClause.ID.Name, getPkg, typeErrors))
		return TypeCheckResult{IsLeft: true, Left: typeErrors}
	}
	config.Reporter.Report(contextmessages.NewTypeCheckSuccessMessage(names, config.TaskName,
		func() info.TypeInfo { return typeInfo }, getPkg,
		func() string { return getErasedGhostCode(pkg, typeInfo) },
		func() string { return getGoifiedGhostCode(pkg, typeInfo) }))
	return TypeCheckResult{Right: typeInfo}
}

// createImportError mirrors Info's private createImportError.
func createImportError(importTarget frontend.AbstractImport, errs []reporting.VerifierError, errNode ast.PNode) []sourcebase.Message {
	// create an error message located at the import statement to indicate errors in the imported package
	// we distinguish between regular errors and packages whose source files could not be found (note that cyclic
	// errors are handled before type-checking)
	// I.e., we report a NotFound error if there is one or alternatively propagate `errs`:
	for _, err := range errs {
		if notFoundErr, ok := err.(*reporting.NotFoundError); ok {
			return sourcebase.ErrorMessage(errNode, notFoundErr.Message(), true)
		}
	}
	const indentation = "    "
	formatted := make([]string, len(errs))
	for i, err := range errs {
		// indent each line of the formatted error by `indentation`:
		var indented strings.Builder
		for _, line := range linesWithSeparators(err.FormattedMessage()) {
			indented.WriteString(indentation)
			indented.WriteString(line)
		}
		formatted[i] = indented.String()
	}
	return sourcebase.ErrorMessage(errNode,
		fmt.Sprintf("Package '%s' contains errors:\n%s", importTarget, strings.Join(formatted, "\n")), true)
}

func getErasedGhostCode(pkg *ast.PPackage, typeInfo info.TypeInfoImpl) string {
	return separation.NewGhostLessPrinter(typeInfo).Format(pkg)
}

func getGoifiedGhostCode(program *ast.PPackage, typeInfo info.TypeInfoImpl) string {
	return separation.NewGoifyingPrinter(typeInfo).Format(program)
}

func getDebugInfo(pkg *ast.PPackage, typeInfo info.TypeInfoImpl) string {
	return info.NewInfoDebugPrettyPrinter(typeInfo).Format(pkg)
}

// ---- Scala library and type-widening helpers ---------------------------------------------------

// translateTypeErrors is `pkg.positions.translate(msgs, TypeError).distinct`. TypeError is a case
// class, so errors are equal iff their messages and positions are.
func translateTypeErrors(pkg *ast.PPackage, msgs []sourcebase.Message) []reporting.VerifierError {
	translated := ast.TranslateMessages(pkg.Positions, msgs, reporting.NewTypeError)
	distinct := make([]reporting.VerifierError, 0, len(translated))
	for _, err := range translated {
		duplicate := false
		for _, seen := range distinct {
			a, b := seen.Position(), err.Position()
			if seen.Message() == err.Message() && (a == b || a != nil && b != nil && a.Equals(b)) {
				duplicate = true
				break
			}
		}
		if !duplicate {
			distinct = append(distinct, err)
		}
	}
	return distinct
}

// parserErrorsAsVerifierErrors is the covariant widening Vector[ParserError] <: Vector[VerifierError].
func parserErrorsAsVerifierErrors(errs []*reporting.ParserError) []reporting.VerifierError {
	out := make([]reporting.VerifierError, len(errs))
	for i, err := range errs {
		out[i] = err
	}
	return out
}

func sourceNames(sources []frontend.Source) []string {
	names := make([]string, len(sources))
	for i, source := range sources {
		names[i] = source.Name()
	}
	return names
}

// importKey renders an AbstractImport such that distinct imports have distinct keys.
func importKey(imp frontend.AbstractImport) string { return fmt.Sprintf("%T:%s", imp, imp) }

func sortedImports(dependentTypeInfo DependentTypeInfo) []frontend.AbstractImport {
	imports := make([]frontend.AbstractImport, 0, len(dependentTypeInfo))
	for importTarget := range dependentTypeInfo {
		imports = append(imports, importTarget)
	}
	sort.Slice(imports, func(i, j int) bool { return importKey(imports[i]) < importKey(imports[j]) })
	return imports
}

// abstractPackageString is the case-class toString of AbstractPackage.
func abstractPackageString(pkg frontend.AbstractPackage) string {
	switch p := pkg.(type) {
	case frontend.NoPackage:
		return fmt.Sprintf("NoPackage(%s)", p.ImportTarget)
	case frontend.BuiltInPackage:
		return "BuiltInPackage"
	case frontend.RegularPackage:
		return fmt.Sprintf("RegularPackage(%s)", p.ID)
	default:
		panic("unmatched AbstractPackage")
	}
}

// optPositionString is the toString of Kiama's Option[Position], including the source's
// case-class rendering.
func optPositionString(position sourcebase.Position, defined bool) string {
	if !defined {
		return "None"
	}
	var source string
	switch s := position.Source.(type) {
	case frontend.FromFileSource:
		source = fmt.Sprintf("FromFileSource(%s,%s,%t)", s.Path, s.Content, s.Builtin)
	case frontend.StringSource:
		source = fmt.Sprintf("StringSource(%s,%s)", s.Content, s.SourceName)
	case frontend.FileSource:
		source = fmt.Sprintf("FileSource(%s,UTF-8)", s.Filename)
	default:
		source = fmt.Sprint(s)
	}
	return fmt.Sprintf("Some(Position(%d,%d,%s))", position.Line, position.Column, source)
}

// linesWithSeparators is StringOps.linesWithSeparators: lines end with "\n", "\r\n" or "\r".
func linesWithSeparators(s string) []string {
	var lines []string
	for start := 0; start < len(s); {
		end := len(s)
		if i := strings.IndexAny(s[start:], "\r\n"); i >= 0 {
			end = start + i + 1
			if s[end-1] == '\r' && end < len(s) && s[end] == '\n' {
				end++
			}
		}
		lines = append(lines, s[start:end])
		start = end
	}
	return lines
}

// formatSeconds is f"${ms / 1000f}%.1f"; java.util.Formatter rounds half up.
func formatSeconds(ms int64) string {
	sign := ""
	if ms < 0 {
		sign, ms = "-", -ms
	}
	tenths := (ms + 50) / 100
	return fmt.Sprintf("%s%d.%d", sign, tenths/10, tenths%10)
}

// scalaFloatToInt is Float.toInt: NaN is 0 and out-of-range values saturate.
func scalaFloatToInt(f float32) int32 {
	switch {
	case f != f:
		return 0
	case f >= math.MaxInt32:
		return math.MaxInt32
	case f <= math.MinInt32:
		return math.MinInt32
	default:
		return int32(f)
	}
}

func taskManagerModeString(mode util.TaskManagerMode) string {
	switch mode {
	case util.Lazy:
		return "Lazy"
	case util.Sequential:
		return "Sequential"
	case util.Parallel:
		return "Parallel"
	default:
		panic("unmatched TaskManagerMode")
	}
}

// ---- logging (LazyLogging) ---------------------------------------------------------------------

// levelTrace is logback's TRACE, which slog lacks. The process's default slog handler decides
// which levels are enabled, as logback's configuration does for `logger`.
const levelTrace = slog.LevelDebug - 4

// logLazily evaluates msg only if level is enabled, as LazyLogging's macros do.
func logLazily(level slog.Level, msg func() string) {
	logger := slog.Default()
	if ctx := context.Background(); logger.Enabled(ctx, level) {
		logger.Log(ctx, level, msg())
	}
}

func logTrace(msg func() string) { logLazily(levelTrace, msg) }
func logDebug(msg func() string) { logLazily(slog.LevelDebug, msg) }
func logInfo(msg func() string)  { logLazily(slog.LevelInfo, msg) }
