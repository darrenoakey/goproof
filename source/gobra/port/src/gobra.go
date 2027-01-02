// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/Gobra.scala,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 (blob 63fb99e2aede37ab823918590ec893f10a00b9da).
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Translation notes:
//   - `object GoVerifier` becomes the GoVerifier* constants and GoVerifierVersion. `trait GoVerifier` is the
//     GoVerifier interface; its concrete bodies are VerifyAllPackages and VerifyCancellable, to which every
//     implementation delegates. Go has no protected members, so Verify and VerifyAst are exported.
//   - Curried and implicit parameters are ordinary trailing parameters.
//   - The for-comprehension over IntermediateVerifierResult is a chain of flatMap calls. As in Scala, only the first
//     step runs on the caller's goroutine, so its panics leave Verify synchronously; every later step runs on the
//     executor and its panics fail the future.
//   - Exceptions are panics. A panic value implementing error is a Scala Exception; any other value is a Throwable
//     that is not an Exception. Fatal Go runtime errors (e.g. stack exhaustion) cannot be recovered at all.
//   - logger is log/slog, as in frontend/parser.go and frontend/info/context/info.go. conf/logback.xml is reproduced by
//     logbackHandler, which GobraRunner installs; a program embedding Gobra keeps its own slog handler.
//   - JVM shutdown hooks are emulated by addShutdownHook and Exit. They run on Exit, SIGINT, SIGTERM and SIGHUP. Go
//     offers no hook for returning from main or a direct os.Exit: an embedding program must leave through Exit.
//   - Packages are verified in order of their id, since Go's map order is random.
//   - The state shared between the result callback and the verification loop is guarded by a mutex. Scala leaves it
//     unsynchronized, which matters only if a package completes after its timeout.
//   - Singletons that Scala initializes from the classpath or by a no-argument constructor are passed in explicitly:
//     the resource-initialized PackageResolver and the GobraExecutionContext factory.
//
// Source/reporting notes (source-only; not build-verified):
//   - frontend.GobraReporter aliases the live reporting.GobraReporter; Report and StatsCollector exist.
//   - Dependency warnings route through reporting.GetMessagesAboutDependencies(statsCollector, pkgID,
//     config.PackageInfoInputMap), keeping reporting independent of frontend.Config.
//   - VerificationTaskFinishedMessage, AppliedInternalTransformsMessage, CopyrightReport, BackTrackInfo and
//     BackTranslate declarations are present; their whole-package source parity/integration is not claimed.
//     INTEGRATION: frontend, backend and ast/internal import reporting. These declarations mention their types, so
//     they cannot be placed in package reporting with their literal signatures without an import cycle.
//   - frontend/desugar.Desugar (Desugar.scala). It must not be in package frontend, because it needs info.TypeInfo
//     and frontend/info imports frontend.
//   - translator.Translate (Translator.scala), returning util.Either[[]reporting.VerifierError, BackendVerifierTask].
//   - backend.Verify exists, but is written against a package frontend/config with accessor methods. The ported
//     Config is the struct frontend.Config and packages are *frontend.PackageInfo, which is what is passed here.
//   - util.DefaultGobraExecutionContext embeds *core.DefaultVerificationExecutionContext, which is provided by the
//     sibling Viper Go module (import path gobra-direct/viper/server/core), not ported in this tree. GobraRunner's
//     factory parameter lets callers supply any util.GobraExecutionContext; cmd/gobra builds the default one.
//   - No frontend.BuiltinResourceLoader (classpath access to builtin/ and stubs/) exists. Hence the resolver parameter.
//   - executionException and nullPointerException are the contracts by which the Silicon port must expose a crash of
//     its Z3 prover. Until it does, such a crash is reported as the original failure.
//   - cmd/gobra/main.go is the main package: it builds GobraRunner with a DefaultGobraExecutionContext factory and
//     calls GobraRunner.Main(os.Args[1:]).
package gobra

import (
	"context"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"math"
	"os"
	"os/signal"
	"path/filepath"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/ast/ast_internal/transform"
	"gobra-direct/backend"
	"gobra-direct/frontend"
	"gobra-direct/frontend/desugar"
	"gobra-direct/frontend/info"
	infocontext "gobra-direct/frontend/info/context"
	"gobra-direct/reporting"
	contextmessages "gobra-direct/reporting/context_messages"
	"gobra-direct/translator"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ---- object GoVerifier -------------------------------------------------------------------------

const (
	GoVerifierCopyright  = "(c) Copyright ETH Zurich 2012 - 2026"
	GoVerifierName       = "Gobra"
	GoVerifierRootLogger = "viper.gobra"
)

// BuildInfoProjectVersion is BuildInfo.projectVersion, i.e. `version` in the pinned build.sbt.
const BuildInfoProjectVersion = "0.1.0-SNAPSHOT"

// BuildInfoGitRevision and BuildInfoGitBranch are generated by sbt-buildinfo from git. A build sets them with
// -ldflags "-X gobra-direct.BuildInfoGitRevision=... -X gobra-direct.BuildInfoGitBranch=...". The initial values are
// the ones build.sbt uses when git cannot be queried.
var (
	BuildInfoGitRevision = "<revision>"
	BuildInfoGitBranch   = "<branch>"
)

// GoVerifierVersion is GoVerifier.version.
func GoVerifierVersion() string {
	buildVersion := BuildInfoGitRevision
	if BuildInfoGitBranch != "master" {
		buildVersion += "@" + BuildInfoGitBranch
	}
	return fmt.Sprintf("%s (%s)", BuildInfoProjectVersion, buildVersion)
}

// ---- trait GoVerifier --------------------------------------------------------------------------

// PackageVerifier holds the members of trait GoVerifier that its concrete bodies depend on.
type PackageVerifier interface {
	Name() string
	// Verify is protected in the Scala trait.
	Verify(pkgInfo *frontend.PackageInfo, config frontend.Config, executor util.GobraExecutionContext) *util.Future[reporting.VerifierResult]
}

type GoVerifier interface {
	PackageVerifier

	// VerifyAllPackages verifies all packages defined in the PackageInfoInputMap of the config.
	// It uses the package identifier to uniquely identify each verification task on a package level.
	// Additionally statistics are collected with the StatsCollector reporter class.
	VerifyAllPackages(config frontend.Config, executor util.GobraExecutionContext) reporting.VerifierResult

	// VerifyCancellable starts the verification of the given package and returns a handle with which the caller can
	// cancel the verification. Cancelling aborts Gobra's compilation stages at the next stage
	// boundary and interrupts running backend verifications (if supported by the backend). The
	// result future completes with reporting.Aborted in that case.
	VerifyCancellable(pkgInfo *frontend.PackageInfo, config frontend.Config, executor util.GobraExecutionContext) VerificationHandle
}

// VerifyAllPackages is the body of GoVerifier.verifyAllPackages.
func VerifyAllPackages(verifier PackageVerifier, config frontend.Config, executor util.GobraExecutionContext) reporting.VerifierResult {
	name := verifier.Name()
	statsCollector := reporting.NewStatsCollector(config.Reporter)
	var mu sync.Mutex // guards warningCount and allVerifierErrors
	warningCount := 0
	var allVerifierErrors []reporting.VerifierError
	var allTimeoutErrors []*reporting.TimeoutError
	var allExceptionErrors []*reporting.ExceptionError
	var infrastructure []reporting.PackageInfrastructureIssue
	isVerifyingMultiplePackages := len(config.PackageInfoInputMap) != 1

	writeStatsReport := func() { writePackageStatsReport(config,statsCollector) }

    registerPackageStatsShutdown(config,statsCollector)

	for _, pkgInfo := range sortedPackages(config) {
		pkgID := pkgInfo.ID()
		slog.Info(fmt.Sprintf("Verifying package %s [%s]", pkgID, time.Now().Format("15:04:05")))
		taskConfig := config
		taskConfig.Reporter = statsCollector
		taskConfig.TaskName = pkgID
		// As in Scala, a panic raised while starting the verification is not attributed to this package.
		verification := verifier.Verify(pkgInfo, taskConfig, executor)
		future := mapFuture(executor, verification, func(result reporting.VerifierResult) struct{} {
			// report that verification of this package has finished in order that `statsCollector` can free space by getting rid of this package's typeInfo
			statsCollector.Report(reporting.VerificationTaskFinishedMessage{TaskName: pkgID})

            accountFinishedPackageResult(result,statsCollector,pkgID,config,name,isVerifyingMultiplePackages,&mu,&warningCount,&allVerifierErrors)
			return struct{}{}
		})
		value, timedOut := awaitResult(future, config.PackageTimeout)
		switch {
		case timedOut:
			slog.Error(fmt.Sprintf("The verification of package %s timed out after %s.", pkgID, config.PackageTimeout))
			statsCollector.Report(reporting.VerificationTaskFinishedMessage{TaskName: pkgID})
            accountTimedOutPackage(statsCollector,pkgID,&allTimeoutErrors)
		case value.Failure != nil:
			// A crash while verifying one package (e.g. silicon's
			// ProverInteractionFailed when a prover process dies) must not
			// abort the verification of the remaining packages.
			logThrowable(fmt.Sprintf("The verification of package %s was aborted by an exception.", pkgID), value.Failure, nil)
			statsCollector.Report(reporting.VerificationTaskFinishedMessage{TaskName: pkgID})
            accountFailedPackage(pkgID,value.Failure,&infrastructure,&allExceptionErrors)
		}
		// Keep the on-disk report current after every package: a later kill
		// that bypasses shutdown hooks (e.g. SIGKILL) then loses at most the
		// statistics of the package that was in flight.
		writeStatsReport()
	}

    return summarizePackageSuite(config,name,statsCollector,isVerifyingMultiplePackages,&mu,&warningCount,
        &allVerifierErrors,&allTimeoutErrors,&allExceptionErrors,&infrastructure)
}

// Actual Gobra.scala:144–183 final suite logs and aggregate native
// result. The ordinary source path calls it in its original position.
// A selected suite must establish its separate source retirement and
// required phase policy before calling; the helper does not imply that
// actual scoped requests are joined or eligible for a verdict.
func summarizePackageSuite(config frontend.Config,name string,statsCollector *reporting.StatsCollector,
    isVerifyingMultiplePackages bool,mu *sync.Mutex,warningCountRef *int,
    allVerifierErrorsRef *[]reporting.VerifierError,allTimeoutErrorsRef *[]*reporting.TimeoutError,
    allExceptionErrorsRef *[]*reporting.ExceptionError,infrastructureRef *[]reporting.PackageInfrastructureIssue,
)reporting.VerifierResult{
	// Print statistics for caching
	if config.CacheFile != nil {
		logDebug(func() string {
			return fmt.Sprintf("Number of cacheable Viper members: %d", statsCollector.GetNumberOfCacheableViperMembers())
		})
		logDebug(func() string {
			return fmt.Sprintf("Number of cached Viper members: %d", statsCollector.GetNumberOfCachedViperMembers())
		})
	}

	// Print general statistics
	logDebug(func() string {
		return fmt.Sprintf("Gobra found %d methods and functions.", statsCollector.GetNumberOfVerifiableMembers())
	})
	logDebug(func() string {
		specMem := statsCollector.GetNumberOfSpecifiedMembers()
		return fmt.Sprintf("%d member%s are explicitly specified.", specMem, addPlural(specMem))
	})
	logDebug(func() string {
		memAssum := statsCollector.GetNumberOfSpecifiedMembersWithAssumptions()
		isOrAre := "is"
		if memAssum != 1 {
			isOrAre = "are"
		}
		return fmt.Sprintf("%d specified member%s of the package under verification %s trusted or abstract.", memAssum, addPlural(memAssum), isOrAre)
	})

	mu.Lock()
	defer mu.Unlock()
    // The existing late result mapper writes these actual variables
    // under mu. Read their current values only after the same lock.
    warningCount:=*warningCountRef
    allVerifierErrors:=*allVerifierErrorsRef
    allTimeoutErrors:=*allTimeoutErrorsRef
    allExceptionErrors:=*allExceptionErrorsRef
    infrastructure:=*infrastructureRef

	// Print warnings
	if warningCount > 0 {
		slog.Debug(fmt.Sprintf("%s reported %d warning%s.", name, warningCount, addPlural(warningCount)))
	}

	// Print errors
	if len(infrastructure) != 0 {
		slog.Error(fmt.Sprintf("%s did not complete verification of %d package%s.", name, len(infrastructure), addPlural(len(infrastructure))))
	} else if isVerifyingMultiplePackages {
		slog.Info(fmt.Sprintf("%s found %d error%s across all verified packages.", name, len(allVerifierErrors), addPlural(len(allVerifierErrors))))
	}
	if len(allTimeoutErrors) > 0 {
		slog.Info(fmt.Sprintf("The verification of %d member%s timed out.", len(allTimeoutErrors), addPlural(len(allTimeoutErrors))))
	}
	if len(allExceptionErrors) > 0 {
		pkgs := make([]string, len(allExceptionErrors))
		for i, err := range allExceptionErrors {
			pkgs[i] = err.PackageID()
		}
		slog.Error(fmt.Sprintf("The verification of %d package%s was aborted by an exception: %s", len(allExceptionErrors), addPlural(len(allExceptionErrors)), strings.Join(pkgs, ", ")))
	}

	allErrors := slices.Clone(allVerifierErrors)
	for _, err := range allTimeoutErrors {
		allErrors = append(allErrors, err)
	}
	for _, err := range allExceptionErrors {
		allErrors = append(allErrors, err)
	}
	if len(infrastructure) != 0 {
		return reporting.VerificationInfrastructureFailure{Packages: infrastructure, Diagnostics: allErrors}
	}
	if len(allErrors) == 0 {
		return reporting.Success
	}
	return reporting.NewFailure(allErrors)
}

// Actual Gobra.scala:85–92 shutdown Stats writer and unfinished-task
// timeout diagnostics. Register the real source hook once per suite;
// no task retirement or verified-result assertion in the hook.
func registerPackageStatsShutdown(config frontend.Config,statsCollector *reporting.StatsCollector){
    addShutdownHook(func(){
        writePackageStatsReport(config,statsCollector)
        for _,err:=range statsCollector.GetTimeoutErrorsForNonFinishedTasks(){slog.Error(err.FormattedMessage())}
    })
}

// Actual Gobra.scala:74–83/139–140 stats report body. The ordinary
// shutdown/per-package closure and selected package owner share it.
func writePackageStatsReport(config frontend.Config,statsCollector *reporting.StatsCollector){
    if config.GobraDirectory==nil{return}
    var statsFile string
    if statsCollector.UsesScopedSourceIndexes(){
        // Actual Gobra.scala path.resolve("stats.json").toFile. Java
        // UnixPath.resolve preserves dot names, including "./", and
        // does not collapse a symlink followed by "..". Use the
        // existing translated Path, not filepath.Join's cleaning.
        // The retained source Path projection is qualified here only
        // for ASCII non-NUL names (native Unicode path normalization
        // and invalid-path admission remain separate source edges).
        directory:=*config.GobraDirectory
        for i:=0;i<len(directory);i++{
            if directory[i]==0||directory[i]>=128{panic(scopedPackageTerminalUnavailable{"source stats output Path projection"})}
        }
        statsFile=rt.NewPath(directory).Resolve("stats.json").String()
    }else{
        statsFile=filepath.Join(*config.GobraDirectory,"stats.json")
    }
    slog.Info("Writing report to "+statsFile)
    if wroteFile:=statsCollector.WriteJSONReportToFile(statsFile);!wroteFile{
        slog.Error(fmt.Sprintf("Could not write to the file %s. Check whether the permissions to the file allow writing to it.",statsFile))
    }
}

// Actual Gobra.scala:129–137 accounting AFTER source TaskFinished. The
// selected caller must establish real retirement authority first; these
// bodies do not report completion or infer backend terminal state.
func accountTimedOutPackage(statsCollector *reporting.StatsCollector,pkgID string,allTimeoutErrors *[]*reporting.TimeoutError){
    errors:=statsCollector.GetTimeoutErrors(pkgID)
    for _,err:=range errors{slog.Error(err.FormattedMessage())}
    *allTimeoutErrors=append(*allTimeoutErrors,errors...)
}
func accountFailedPackage(pkgID string,failure any,infrastructure *[]reporting.PackageInfrastructureIssue,allExceptionErrors *[]*reporting.ExceptionError){
    cause:=asError(failure)
    var unresolved *info.TypeCheckInfrastructureError
    if errors.As(cause,&unresolved){
        *infrastructure=append(*infrastructure,reporting.PackageInfrastructureIssue{PackageID:pkgID,Cause:unresolved})
    }else{
        *allExceptionErrors=append(*allExceptionErrors,reporting.NewExceptionError(pkgID,cause))
    }
}

// Actual Gobra.scala:103–121 post-TaskFinished package-result accounting.
// The source result mapper must already have performed its own actual
// task-finished event; this helper neither retires a holder nor certifies
// backend terminality. Selected source collection readers use the actual
// retained indexes; ordinary native reader behavior remains unchanged.
func accountFinishedPackageResult(result reporting.VerifierResult,statsCollector *reporting.StatsCollector,
    pkgID string,config frontend.Config,name string,isVerifyingMultiplePackages bool,
    mu *sync.Mutex,warningCount *int,allVerifierErrors *[]reporting.VerifierError,
){
    if statsCollector.UsesScopedSourceIndexes(){
        // Actual retained source Config keys and source warning Set
        // iterator. No native map fallback or sorted approximation.
        keys,known:=config.ScopedSourcePackageKeys()
        if !known{panic(scopedPackageTerminalUnavailable{"source warning package map"})}
        warnings:=statsCollector.SourceMessagesAboutDependencies(pkgID,keys)
        mu.Lock()
        *warningCount=int(int32(*warningCount)+int32(len(warnings)))
        mu.Unlock()
        for _,w:=range warnings{slog.Debug(w)}
    }else{
	warnings := reporting.GetMessagesAboutDependencies(statsCollector, pkgID, config.PackageInfoInputMap)
	mu.Lock()
	*warningCount += len(warnings)
	mu.Unlock()
	for w := range warnings {
		slog.Debug(w)
	}
    }

	suffix := ""
	if isVerifyingMultiplePackages {
		suffix = " in package " + pkgID
	}
	switch failure, isFailure := result.(reporting.Failure); {
	case isFailure:
		errors := failure.Errors()
		slog.Error(fmt.Sprintf("%s found %d error%s%s.", name, len(errors), addPlural(len(errors)), suffix))
		if config.NoStreamErrors {
			for _, err := range errors {
				slog.Error("\t" + err.FormattedMessage())
			}
		}
		mu.Lock()
		*allVerifierErrors = append(*allVerifierErrors, errors...)
		mu.Unlock()
	case result == reporting.Aborted:
		slog.Info(fmt.Sprintf("the verification%s has been aborted.", suffix))
	case result == reporting.Skipped:
		slog.Info(fmt.Sprintf("the verification%s has been skipped.", suffix))
	case result == reporting.Success:
		slog.Info(fmt.Sprintf("%s found 0 errors%s.", name, suffix))
	}
}

func addPlural(n int) string {
	if n != 1 {
		return "s"
	}
	return ""
}

func sortedPackages(config frontend.Config) []*frontend.PackageInfo {
	pkgs := make([]*frontend.PackageInfo, 0, len(config.PackageInfoInputMap))
	for pkgInfo := range config.PackageInfoInputMap {
		pkgs = append(pkgs, pkgInfo)
	}
	slices.SortFunc(pkgs, func(a, b *frontend.PackageInfo) int { return strings.Compare(a.ID(), b.ID()) })
	return pkgs
}

// VerifyCancellable is the body of GoVerifier.verifyCancellable.
func VerifyCancellable(verifier PackageVerifier, pkgInfo *frontend.PackageInfo, config frontend.Config, executor util.GobraExecutionContext) VerificationHandle {
	return &verificationHandle{result: verifier.Verify(pkgInfo, config, executor), abortSignal: config.AbortSignal}
}

// VerificationHandle is a handle to a running verification, see GoVerifier.VerifyCancellable.
type VerificationHandle interface {
	Result() *util.Future[reporting.VerifierResult]
	Cancel()
}

type verificationHandle struct {
	result      *util.Future[reporting.VerifierResult]
	abortSignal *util.AbortSignal
}

func (h *verificationHandle) Result() *util.Future[reporting.VerifierResult] { return h.result }
func (h *verificationHandle) Cancel()                                        { h.abortSignal.Abort() }

// ---- trait GoIdeVerifier -----------------------------------------------------------------------

type GoIdeVerifier interface {
	// VerifyAst is protected in the Scala trait.
	VerifyAst(config frontend.Config, pkgInfo *frontend.PackageInfo, ast *vpr.Program, backtrack reporting.BackTrackInfo, executor util.GobraExecutionContext) *util.Future[reporting.VerifierResult]
}

// ---- class Gobra -------------------------------------------------------------------------------

// Gobra implements GoVerifier and GoIdeVerifier.
type Gobra struct {
	resolver frontend.PackageResolver
}

var (
	_ GoVerifier    = (*Gobra)(nil)
	_ GoIdeVerifier = (*Gobra)(nil)
)

// NewGobra requires the resolver returned by frontend.LoadPackageResolverBuiltinResources, which Scala holds in the
// PackageResolver singleton. Its header check is Config.sourceHasHeader, as in the source.
func NewGobra(resolver frontend.PackageResolver) *Gobra {
	return &Gobra{resolver: withHeaderCheck(resolver)}
}

func withHeaderCheck(resolver frontend.PackageResolver) frontend.PackageResolver {
	resolver.SourceHasHeader = func(source frontend.Source) bool {
		return frontend.Header.MatchString(source.SourceContent())
	}
	return resolver
}

// Name is getClass.getSimpleName.
func (g *Gobra) Name() string { return "Gobra" }

func (g *Gobra) VerifyAllPackages(config frontend.Config, executor util.GobraExecutionContext) reporting.VerifierResult {
	return VerifyAllPackages(g, config, executor)
}

func (g *Gobra) VerifyCancellable(pkgInfo *frontend.PackageInfo, config frontend.Config, executor util.GobraExecutionContext) VerificationHandle {
	return VerifyCancellable(g, pkgInfo, config, executor)
}

func (g *Gobra) Verify(pkgInfo *frontend.PackageInfo, config frontend.Config, executor util.GobraExecutionContext) *util.Future[reporting.VerifierResult] {
	return g.verifyWithObserver(pkgInfo, config, executor, nil, nil)
}

func (g *Gobra) verifyWithObserver(pkgInfo *frontend.PackageInfo, config frontend.Config, executor util.GobraExecutionContext, observe func(string, *frontend.Config), observeDispatch func(string, int, int)) *util.Future[reporting.VerifierResult] {
	stage := func(name string, cfg *frontend.Config) {
		if observe != nil {
			observe(name, cfg)
		}
	}
	type verifierResult = reporting.IntermediateVerifierResult[reporting.VerifierResult]
	result := flatMap(executor, g.GetAndMergeInFileConfig(config, pkgInfo), func(finalConfig frontend.Config) verifierResult {
		stage("config", &finalConfig)
		setLogLevel(finalConfig)
		stage("parse", nil)
		parsing := g.performParsing(finalConfig, pkgInfo, executor)
		return flatMapUnlessAborted(executor, finalConfig, parsing, func(parseResults map[frontend.AbstractPackage]frontend.ParseResult) verifierResult {
			stage("typecheck", nil)
			typeChecking := g.performTypeChecking(finalConfig, pkgInfo, parseResults, executor)
			return flatMapUnlessAborted(executor, finalConfig, typeChecking, func(typeInfo info.TypeInfo) verifierResult {
				stage("desugar", nil)
				desugaring := g.performDesugaring(finalConfig, typeInfo, executor)
				return flatMapUnlessAborted(executor, finalConfig, desugaring, func(program *in.Program) verifierResult {
					stage("transform", nil)
					transformations := g.performInternalTransformations(finalConfig, pkgInfo, program)
					return flatMapUnlessAborted(executor, finalConfig, transformations, func(program *in.Program) verifierResult {
						stage("encode", nil)
						encoding := g.performViperEncoding(finalConfig, pkgInfo, program)
						return flatMapUnlessAborted(executor, finalConfig, encoding, func(viperTask backend.BackendVerifierTask) verifierResult {
							stage("verify", &finalConfig)
							return g.performVerificationObserved(finalConfig, pkgInfo, viperTask, executor, observeDispatch)
						})
					})
				})
			})
		})
	})
	return merge(executor, result)
}

// abortCheckpoint fails an aborted result (left) if the verification has been aborted.
func abortCheckpoint(config frontend.Config) reporting.IntermediateVerifierResult[struct{}] {
	if config.AbortSignal.IsAborted() {
		return reporting.LeftVerifierResult[struct{}](reporting.Aborted)
	}
	return reporting.RightVerifierResult(struct{}{})
}

// flatMapUnlessAborted is `r <- step; _ <- abortCheckpoint(config); next(r)`.
func flatMapUnlessAborted[R, S any](executor util.FutureExecutor, config frontend.Config, step reporting.IntermediateVerifierResult[R], next func(R) reporting.IntermediateVerifierResult[S]) reporting.IntermediateVerifierResult[S] {
    return flatMapUnlessAbortedWithProducerJoin(executor,config,step,next,nil)
}

// The source abort checkpoint is still its own Future transformation.
func flatMapUnlessAbortedWithProducerJoin[R,S any](executor util.FutureExecutor,config frontend.Config,step reporting.IntermediateVerifierResult[R],next func(R) reporting.IntermediateVerifierResult[S],reserve func()func()) reporting.IntermediateVerifierResult[S] {
    return flatMapWithProducerJoin(executor,step,func(r R) reporting.IntermediateVerifierResult[S]{
        return flatMapWithProducerJoin(executor,abortCheckpoint(config),func(struct{}) reporting.IntermediateVerifierResult[S]{return next(r)},reserve)
    },reserve)
}

func (g *Gobra) VerifyAst(config frontend.Config, pkgInfo *frontend.PackageInfo, ast *vpr.Program, backtrack reporting.BackTrackInfo, executor util.GobraExecutionContext) *util.Future[reporting.VerifierResult] {
	viperTask := backend.BackendVerifierTask{Program: ast, Backtrack: backtrack}
	return merge(executor, g.performVerification(config, pkgInfo, viperTask, executor))
}

// executionException is java.util.concurrent.ExecutionException. PROVISIONAL contract, see the file comment.
type executionException interface {
	error
	ExecutionCause() any
}

// nullPointerException is java.lang.NullPointerException with the file name of its topmost stack frame, or false if
// the stack trace is empty. PROVISIONAL contract, see the file comment.
type nullPointerException interface {
	error
	NullPointerOrigin() (fileName string, ok bool)
}

func isKnownZ3Bug(e executionException) bool {
	for {
		switch cause := e.ExecutionCause().(type) {
		case executionException:
			e = cause // follow nested exception
		case nullPointerException:
			fileName, ok := cause.NullPointerOrigin()
			return ok && fileName == "Z3ProverStdIO.scala"
		default:
			return false
		}
	}
}

// The character class is Java's `.`, which excludes more line terminators than Go's.
var inFileConfigRegex = regexp.MustCompile(`##\(([^\n\r\x{85}\x{2028}\x{2029}]*)\)`)

// GetAndMergeInFileConfig parses all inputFiles given in the current config for in-file command line options (wrapped with "## (...)")
// These in-file command options get combined for all files and merged into an InputConfig.
// The current config is then updated with the merged InputConfig and returned.
func (g *Gobra) GetAndMergeInFileConfig(config frontend.Config, pkgInfo *frontend.PackageInfo) reporting.IntermediateVerifierResult[frontend.Config] {
    return g.mergeInFileSourceInputs(config,packageInputs(config,pkgInfo),nil)
}
// Shared actual source body after packageInfoInputMap.apply, with no
// change to existing in-file parse/merge evaluation.
func (g *Gobra) mergeInFileSourceInputs(config frontend.Config,inputs []frontend.Source,exitOwner *frontend.ScopedCLIExitOwner) reporting.IntermediateVerifierResult[frontend.Config]{
	var errors []reporting.VerifierError
	var inFileInputConfigs []frontend.InputConfig
	for _, input := range inputs {
		matches := inFileConfigRegex.FindAllStringSubmatch(input.SourceContent(), -1)
		if len(matches) == 0 {
			continue
		}
		// our current "merge" strategy for potentially different, duplicate, or even contradicting configurations is to concatenate them:
		var configString []string
		for _, m := range matches {
			configString = append(configString, splitAtSpaces(m[1])...)
		}
        var inputConfig frontend.InputConfig
        var errs frontend.ConfigErrors
        if exitOwner!=nil{
            inputConfig,errs=frontend.InputConfigParseCliArgsForScopedCLI(configString,absoluteParent(input.Name()),exitOwner)
        }else{
            inputConfig,errs=frontend.InputConfigParseCliArgs(configString,absoluteParent(input.Name()))
        }
		if len(errs) > 0 {
			errors = append(errors, errs...)
		} else {
			inFileInputConfigs = append(inFileInputConfigs, inputConfig)
		}
	}
	if len(errors) > 0 {
		return reporting.LeftVerifierResult[frontend.Config](reporting.NewFailure(errors))
	}
	// merge all in-file InputConfigs together, then apply to the original config:
	mergedInputConfig := frontend.InputConfig{}
	for _, inputConfig := range inFileInputConfigs {
		mergedInputConfig = mergedInputConfig.Merge(inputConfig)
	}
	return reporting.RightVerifierResult(config.ApplyInputConfig(mergedInputConfig))
}

// packageInputs is config.packageInfoInputMap(pkgInfo). The Go map is keyed by pointer, while Scala's PackageInfo
// equality is by id.
func packageInputs(config frontend.Config, pkgInfo *frontend.PackageInfo) []frontend.Source {
	if inputs, ok := config.PackageInfoInputMap[pkgInfo]; ok {
		return inputs
	}
	for info, inputs := range config.PackageInfoInputMap {
		if pkgInfo.Equals(info) {
			return inputs
		}
	}
	panic(fmt.Errorf("key not found: %s", pkgInfo.ID()))
}

func packageInputNames(config frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	inputs := packageInputs(config, pkgInfo)
	names := make([]string, len(inputs))
	for i, input := range inputs {
		names[i] = input.Name()
	}
	return names
}

// splitAtSpaces is Java's s.split(" "): trailing empty strings are dropped, unless s contains no space at all.
func splitAtSpaces(s string) []string {
	if !strings.Contains(s, " ") {
		return []string{s}
	}
	parts := strings.Split(s, " ")
	for len(parts) > 0 && parts[len(parts)-1] == "" {
		parts = parts[:len(parts)-1]
	}
	return parts
}

// absoluteParent is Option(Paths.get(name).toAbsolutePath.getParent), as in getAndMergeInFileConfig of
// src/main/scala/viper/gobra/Gobra.scala. Unlike filepath.Abs, toAbsolutePath does not remove "." and "..".
func absoluteParent(name string) *string {
	parent := rt.NewPath(name).ToAbsolutePath().GetParent()
	if parent == nil {
		return nil
	}
	path := parent.String()
	return &path
}

func setLogLevel(config frontend.Config) {
	level := slogLevel(config.LogLevel)
	rootLogLevel.Set(level)
	// Covers programs that embed Gobra and keep slog's initial handler.
	slog.SetLogLoggerLevel(level)
}

// performParsing returns a left if parsing of the package identified by `pkgInfo` failed. Note that a right does not imply
// that all imported packages have been parsed successfully (this is only checked during type-checking)
func (g *Gobra) performParsing(config frontend.Config, pkgInfo *frontend.PackageInfo, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[map[frontend.AbstractPackage]frontend.ParseResult] {
    return g.performParsingWithProducerJoin(config,pkgInfo,executor,nil)
}
func (g *Gobra) performParsingWithProducerJoin(config frontend.Config,pkgInfo *frontend.PackageInfo,executor util.GobraExecutionContext,reserve func()func()) reporting.IntermediateVerifierResult[map[frontend.AbstractPackage]frontend.ParseResult]{
	if !config.ShouldParse {
		return reporting.LeftVerifierResult[map[frontend.AbstractPackage]frontend.ParseResult](reporting.Skipped)
	}
	start := time.Now()
    var res reporting.IntermediateVerifierResult[map[frontend.AbstractPackage]frontend.ParseResult]
    if reserve!=nil{res=frontend.ParseWithProducerJoin(config,pkgInfo,executor,g.resolver,reserve)}else{res=frontend.Parse(config,pkgInfo,executor,g.resolver)}
	// As in Scala, this measures starting the parser, whose result is a future.
	logDebug(func() string { return fmt.Sprintf("parser phase done, took %ss", secondsSince(start)) })
	return res
}

func (g *Gobra) performTypeChecking(config frontend.Config, pkgInfo *frontend.PackageInfo, parseResults map[frontend.AbstractPackage]frontend.ParseResult, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[info.TypeInfo] {
	if !config.ShouldTypeCheck {
		return reporting.LeftVerifierResult[info.TypeInfo](reporting.Skipped)
	}
	checked := infocontext.Check(config, frontend.RegularPackage{ID: pkgInfo.ID()}, parseResults, executor, g.resolver)
	return reporting.IntermediateVerifierResult[info.TypeInfo]{
		Value: mapFuture(executor, checked.Value, func(res util.Either[[]reporting.VerifierError, info.TypeInfo]) stepResult[info.TypeInfo] {
			if res.IsLeft {
				return stepResult[info.TypeInfo]{IsLeft: true, Left: reporting.NewFailure(res.Left)}
			}
			return stepResult[info.TypeInfo]{Right: res.Right}
		}),
	}
}

func (g *Gobra) performDesugaring(config frontend.Config, typeInfo info.TypeInfo, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[*in.Program] {
	if !config.ShouldDesugar {
		return reporting.LeftVerifierResult[*in.Program](reporting.Skipped)
	}
	start := time.Now()
	res := reporting.RightVerifierResult(desugar.Desugar(config, typeInfo, executor))
	logDebug(func() string { return fmt.Sprintf("desugaring done, took %ss", secondsSince(start)) })
	return res
}

// performInternalTransformations applies transformations to programs in the internal language. Currently, only adds overflow checks but it can
// be easily extended to perform more transformations
func (g *Gobra) performInternalTransformations(config frontend.Config, pkgInfo *frontend.PackageInfo, program *in.Program) reporting.IntermediateVerifierResult[*in.Program] {
	// constant propagation does not cause duplication of verification errors caused
	// by overflow checks (if enabled) because all overflows in constant declarations
	// can be found by the well-formedness checks.
	start := time.Now()
	transformations := []transform.InternalTransform{transform.CGEdgesTerminationTransform, transform.ConstantPropagation}
	if config.CheckOverflows {
		transformations = append(transformations, transform.OverflowChecksTransform)
	}
	result := program
	for _, transf := range transformations {
		result = transf.Transform(result)
	}
	logDebug(func() string { return fmt.Sprintf("internal transformations done, took %ss", secondsSince(start)) })
	config.Reporter.Report(contextmessages.NewAppliedInternalTransformsMessage(
		packageInputNames(config, pkgInfo), func() *in.Program { return result }))
	return reporting.RightVerifierResult(result)
}

func (g *Gobra) performViperEncoding(config frontend.Config, pkgInfo *frontend.PackageInfo, program *in.Program) reporting.IntermediateVerifierResult[backend.BackendVerifierTask] {
	if !config.ShouldViperEncode {
		return reporting.LeftVerifierResult[backend.BackendVerifierTask](reporting.Skipped)
	}
	start := time.Now()
	res := translator.Translate(program, pkgInfo, config)
	logDebug(func() string { return fmt.Sprintf("Viper encoding done, took %ss", secondsSince(start)) })
	if res.IsLeft {
		return reporting.LeftVerifierResult[backend.BackendVerifierTask](reporting.NewFailure(res.Left))
	}
	return reporting.RightVerifierResult(res.Right)
}

func (g *Gobra) performVerification(config frontend.Config, pkgInfo *frontend.PackageInfo, viperTask backend.BackendVerifierTask, executor util.GobraExecutionContext) reporting.IntermediateVerifierResult[reporting.VerifierResult] {
	return g.performVerificationObserved(config, pkgInfo, viperTask, executor, nil)
}

func (g *Gobra) performVerificationObserved(config frontend.Config, pkgInfo *frontend.PackageInfo, viperTask backend.BackendVerifierTask, executor util.GobraExecutionContext, observeDispatch func(string, int, int)) reporting.IntermediateVerifierResult[reporting.VerifierResult] {
    return g.performVerificationWithNativeTerminal(config,pkgInfo,viperTask,executor,observeDispatch,nil)
}

// Actual selected source verification uses the same result conversion
// and recoveries with the one root-owned backend tracker.
func (g *Gobra) performVerificationWithNativeTerminal(config frontend.Config,pkgInfo *frontend.PackageInfo,viperTask backend.BackendVerifierTask,
    executor util.GobraExecutionContext,observeDispatch func(string,int,int),terminal *backend.ScopedBackendTerminalTracker,
) reporting.IntermediateVerifierResult[reporting.VerifierResult]{
	if !config.ShouldVerify {
		return reporting.LeftVerifierResult[reporting.VerifierResult](reporting.Skipped)
	}
    reserve:=config.ScopedGobraProducerJoin()
    var verification reporting.IntermediateVerifierResult[backend.BackendResult]
    if terminal!=nil{
        verification=backend.VerifyWithScopedNativeTerminal(viperTask,pkgInfo,config,executor,terminal)
    }else{
        verification=backend.VerifyWithDispatchObserver(viperTask,pkgInfo,config,executor,observeDispatch)
    }
	translated := flatMapWithProducerJoin(executor, verification, func(result backend.BackendResult) reporting.IntermediateVerifierResult[reporting.VerifierResult] {
		return reporting.RightVerifierResult[reporting.VerifierResult](reporting.BackTranslate(result, config))
	},reserve)
	// Pinned Scala performs these as two successive Future transformations.
	// Preserve the scheduling boundary: an abort can arrive after the first
	// recovery has forwarded/translated a failure but before the second runs.
	classified := recoverFutureWithProducerJoin(executor, translated.Value, func(failure any) util.FutureValue[stepResult[reporting.VerifierResult]] {
		if e, ok := failure.(executionException); ok && isKnownZ3Bug(e) {
			failure = util.NewKnownZ3BugException("Encountered a known Z3 bug. Please, execute the file again.")
		}
		return util.FutureValue[stepResult[reporting.VerifierResult]]{Failure: failure}
	},reserve)
	fut := recoverFutureWithProducerJoin(executor, classified, func(failure any) util.FutureValue[stepResult[reporting.VerifierResult]] {
        aborted:=config.AbortSignal.IsAborted()
        // A source-law technical refusal is not a source backend
        // exception and must never be promoted to semantic Aborted.
        if terminal!=nil{
            if _,unknown:=failure.(*reporting.ScopedSourceCausedByUnavailable);unknown{
                return util.FutureValue[stepResult[reporting.VerifierResult]]{Failure:failure}
            }
        }
		if aborted {
			return util.FutureValue[stepResult[reporting.VerifierResult]]{Result: stepResult[reporting.VerifierResult]{IsLeft: true, Left: reporting.Aborted}}
		}
		return util.FutureValue[stepResult[reporting.VerifierResult]]{Failure: failure}
	},reserve)
	return reporting.IntermediateVerifierResult[reporting.VerifierResult]{Value: fut}
}

// ---- class GobraFrontend and object GobraRunner ------------------------------------------------

type GobraFrontend struct {
	resolver frontend.PackageResolver
}

// NewGobraFrontend takes the resource-initialized package resolver, see NewGobra.
func NewGobraFrontend(resolver frontend.PackageResolver) *GobraFrontend {
	return &GobraFrontend{resolver: resolver}
}

func (f *GobraFrontend) CreateVerifier() GoVerifier { return NewGobra(f.resolver) }

type GobraRunner struct {
	*GobraFrontend
	newExecutionContext func() util.GobraExecutionContext
}

// NewGobraRunner takes the resource-initialized package resolver, see NewGobra, and the counterpart of
// `new DefaultGobraExecutionContext()`.
func NewGobraRunner(resolver frontend.PackageResolver, newExecutionContext func() util.GobraExecutionContext) *GobraRunner {
	util.ViolationCondition(newExecutionContext != nil, func() string { return "GobraRunner requires an execution context factory" })
	return &GobraRunner{GobraFrontend: NewGobraFrontend(resolver), newExecutionContext: newExecutionContext}
}

// Main runs Gobra with the given command line arguments, excluding the program name, and exits the process.
func (r *GobraRunner) Main(args []string) {
	slog.SetDefault(slog.New(&logbackHandler{out: os.Stdout, mu: &sync.Mutex{}}))
	r.bindFrontend()

	executor := r.newExecutionContext()
	verifier := r.CreateVerifier()
	exitCode := 0
	defer func() {
		// Every panic must be handled here. Otherwise, exiting with the still unmodified exit code 0 would hide it.
		if failure := recover(); failure != nil {
			reportFailure(verifier, failure, debug.Stack())
			exitCode = 1
		}
		terminate(executor)
		Exit(exitCode)
	}()
	exitCode = r.run(verifier, args, executor)
}

// bindFrontend binds what Config.scala takes from this file and from the PackageResolver singleton.
func (r *GobraRunner) bindFrontend() {
	frontend.CLIBuildVersion = GoVerifierVersion()
	// sys.exit runs the shutdown hooks, also for a help or version request in an in-file configuration.
	frontend.CLIExitHandler = func(e frontend.CLIExit) {
		fmt.Print(e.Output)
		Exit(e.Code)
	}
    r.bindFrontendSourceResolver()
}
func (r *GobraRunner) bindScopedSourceFrontend(){
    frontend.CLIBuildVersion=GoVerifierVersion()
    r.bindFrontendSourceResolver()
}
func (r *GobraRunner) bindFrontendSourceResolver(){
	resolver := withHeaderCheck(r.resolver)
	frontend.SourceFileResolver = func(dir string, recursive, onlyFilesWithHeader bool) []frontend.Source {
		inputResource := (&frontend.FileResource{}).Resolve(dir) // FileResource(dir)
		resources := resolver.GetSourceFiles(inputResource, recursive, onlyFilesWithHeader)
		sources := make([]frontend.Source, len(resources))
		for i, resource := range resources {
			sources[i] = resource.AsSource()
			// we do not need the underlying resources anymore, thus close them:
			resource.Close()
		}
		return sources
	}
}

// prepareRunnerConfig is the existing actual CLI preflight, through
// config creation, copyright, print-only and native backend admission.
// A false proceed without technical unavailability is the original
// early exit code; no suite was launched. Native availability failure
// is separate for the selected source owner.
func (r *GobraRunner) prepareRunnerConfig(args []string,exitOwner *frontend.ScopedCLIExitOwner)(config frontend.Config,code int,proceed bool,unavailable error){
	inputConfig, exit, err := frontend.ParseCLIArgs(args)
	if exit != nil {
        if exitOwner!=nil{exitOwner.Request(*exit,true)}else{frontend.CLIExitHandler(*exit)}
		return frontend.Config{},exit.Code,false,nil
	}
	if err != nil {
		// ScallopConf.errorMessageHandler. DEVIATION: on an interactive console, Scallop prints its name in red.
		fmt.Fprintf(os.Stderr, "[scallop] Error: %s\n", err)
        if exitOwner!=nil{exitOwner.Request(frontend.CLIExit{Code:1},false)}else{Exit(1)}
	}
    var errs frontend.ConfigErrors
    if exitOwner!=nil{
        config,errs=inputConfig.ConfigForScopedCLI(false,false,exitOwner)
    }else{
        config,errs=inputConfig.Config(false,false)
    }
	if len(errs) > 0 {
		for _, err := range errs {
			slog.Error(err.FormattedMessage())
		}
		return frontend.Config{},1,false,nil
	}
	// Print copyright report
	config.Reporter.Report(reporting.CopyrightReport{Text: fmt.Sprintf("%s %s\n%s", GoVerifierName, GoVerifierVersion(), GoVerifierCopyright)})
	if printConfig := inputConfig.PrintConfig.Value; printConfig != nil && *printConfig {
		fmt.Println(config.FormattedSummary())
		return frontend.Config{},0,false,nil
	}
	if config.ShouldVerify {
		if err := backend.CheckViperBackend(config.BackendOrDefault()); err != nil {
            // Native backend availability is an explicit deployment
            // gate, not a GobraRunner.scala preflight result. Keep
            // ordinary CLI behavior; the selected source owner must
            // retain technical unavailability, never finalize as an
            // actual config Left or print-only result.
            if exitOwner!=nil{return config,0,false,err}
			slog.Error(err.Error())
			return frontend.Config{},1,false,nil
		}
	}
	return config,0,true,nil
}

func (r *GobraRunner) run(verifier GoVerifier, args []string, executor util.GobraExecutionContext) int {
    config,code,proceed,_:=r.prepareRunnerConfig(args,nil)
    if !proceed{return code}
    return runnerResultExitCode(verifier.VerifyAllPackages(config,executor))
}

// Same original source result classification for both consumers.
// A source-incomplete owner is not a VerifierResult and cannot enter here.
func runnerResultExitCode(result reporting.VerifierResult)int{
	switch result.(type) {
	case reporting.Failure, reporting.VerificationInfrastructureFailure:
		return 1
	}
	if result == reporting.Aborted {
		return 1
	}
	return 0
}

// reportFailure is the `catch` block of GobraRunner.main. All of its cases yield exit code 1.
func reportFailure(verifier GoVerifier, failure any, stack []byte) {
	switch e := failure.(type) {
	case *util.UglyErrorMessage:
		slog.Error(fmt.Sprintf("%s has found 1 error: ", verifier.Name()))
		// util declares only the part of reporting.VerifierError that does not cause an import cycle.
		slog.Error("\t" + e.VerifierError.(reporting.VerifierError).FormattedMessage())
	case *util.LogicException:
		slog.Error("An assumption was violated during execution.")
		logThrowable(e.Error(), e, stack)
	case *util.KnownZ3BugException:
		logThrowable(e.Error(), e, stack)
	case error:
		slog.Error("An unknown Exception was thrown.")
		logThrowable(e.Error(), e, stack)
	default:
		slog.Error(fmt.Sprintf("%s terminated abnormally.", verifier.Name()))
		logThrowable(fmt.Sprint(e), e, stack)
	}
}

// terminateTimeoutMSec is the default argument of VerificationExecutionContext.terminate.
const terminateTimeoutMSec int64 = 1000

func terminate(executor util.GobraExecutionContext) {
	// A panic here must not prevent Exit such that exiting the process runs the shutdown hooks.
	defer func() {
		if failure := recover(); failure != nil {
			slog.Error(fmt.Sprintf("Terminating the execution context failed: %v", failure))
		}
	}()
	executor.Terminate(terminateTimeoutMSec)
}

// ---- futures (scala.concurrent.Future, scalaz.EitherT) -----------------------------------------

// stepResult is the Either inside an IntermediateVerifierResult.
type stepResult[R any] = util.Either[reporting.NegativeVerifierResult, R]

// awaitReady is Await.ready(f, Duration.Inf).value.get.
func awaitReady[T any](f *util.Future[T]) util.FutureValue[T] {
	func() {
		defer func() { _ = recover() }() // Await raises the failure, which Value returns below
		f.Await()
	}()
	value, _ := f.Value()
	return value
}

// awaitResult is Await.result(f, timeout), except that a failure is returned instead of raised.
func awaitResult[T any](f *util.Future[T], timeout frontend.PackageTimeout) (value util.FutureValue[T], timedOut bool) {
    return awaitResultWithProducerJoin(f,timeout,nil)
}

// The future actual outer source owner may observe its existing finite
// timeout under its own launch join. A timeout never releases the waiter;
// only the actual waiter return does. Ready and infinite paths create no
// new goroutine, and the returned result/timeout is unchanged.
func awaitResultWithProducerJoin[T any](f *util.Future[T], timeout frontend.PackageTimeout,reserve func()func()) (value util.FutureValue[T], timedOut bool) {
	if value, done := f.Value(); done {
		return value, false
	}
	if timeout.Inf {
		return awaitReady(f), false
	}
	ready := make(chan util.FutureValue[T], 1)
	util.StartJoinedTaskProducer(reserve,func(){ready <- awaitReady(f)})
	timer := time.NewTimer(timeout.D)
	defer timer.Stop()
	select {
	case value := <-ready:
		return value, false
	case <-timer.C:
		return util.FutureValue[T]{}, true
	}
}

// transformWith is Future.transformWith: next runs on the executor once f has completed, and its panics fail the
// returned future. So does an executor that rejects the task, which happens if f completes after termination.
func transformWith[T, R any](executor util.FutureExecutor, f *util.Future[T], next func(util.FutureValue[T]) *util.Future[R]) *util.Future[R] {
    return transformWithProducerJoin(executor,f,next,nil)
}

// Actual outer native Future continuation has three producer lifetimes:
// source waiter, executor transform, and following-result transfer waiter.
// Reserve each before go/submission while its parent is outstanding. A
// completed promise never stands for the producer's actual return.
func transformWithProducerJoin[T,R any](executor util.FutureExecutor,f *util.Future[T],next func(util.FutureValue[T])*util.Future[R],reserve func()func()) *util.Future[R] {
	out := util.NewFuture[R]()
	failOnPanic := func() {
		if failure := recover(); failure != nil {
			out.Complete(util.FutureValue[R]{Failure: failure})
		}
	}
    util.StartJoinedTaskProducer(reserve,func() {
		defer failOnPanic()
		value := awaitReady(f)
        util.SubmitJoinedTaskProducer(executor,reserve,func() {
			defer failOnPanic()
			following := next(value)
            util.StartJoinedTaskProducer(reserve,func(){out.Complete(awaitReady(following))})
		})
	})
	return out
}

func completedFuture[T any](value util.FutureValue[T]) *util.Future[T] {
	f := util.NewFuture[T]()
	f.Complete(value)
	return f
}

// mapFuture is Future.map. In contrast to util.MapFuture, it tolerates an executor that rejects the task.
func mapFuture[T, R any](executor util.FutureExecutor, f *util.Future[T], mapper func(T) R) *util.Future[R] {
    return mapFutureWithProducerJoin(executor,f,mapper,nil)
}
func mapFutureWithProducerJoin[T,R any](executor util.FutureExecutor,f *util.Future[T],mapper func(T)R,reserve func()func()) *util.Future[R] {
	return transformWithProducerJoin(executor, f, func(value util.FutureValue[T]) *util.Future[R] {
		if value.Failure != nil {
			return completedFuture(util.FutureValue[R]{Failure: value.Failure})
		}
		return completedFuture(util.FutureValue[R]{Result: mapper(value.Result)})
	},reserve)
}

// recoverFuture is Future.recoverWith and Future.recover for a handler that is defined for every failure.
func recoverFuture[T any](executor util.FutureExecutor, f *util.Future[T], handler func(failure any) util.FutureValue[T]) *util.Future[T] {
    return recoverFutureWithProducerJoin(executor,f,handler,nil)
}
func recoverFutureWithProducerJoin[T any](executor util.FutureExecutor,f *util.Future[T],handler func(any)util.FutureValue[T],reserve func()func()) *util.Future[T] {
	return transformWithProducerJoin(executor, f, func(value util.FutureValue[T]) *util.Future[T] {
		if value.Failure != nil {
			value = handler(value.Failure)
		}
		return completedFuture(value)
	},reserve)
}

// flatMap is EitherT.flatMap.
func flatMap[R, S any](executor util.FutureExecutor, step reporting.IntermediateVerifierResult[R], next func(R) reporting.IntermediateVerifierResult[S]) reporting.IntermediateVerifierResult[S] {
    return flatMapWithProducerJoin(executor,step,next,nil)
}
func flatMapWithProducerJoin[R,S any](executor util.FutureExecutor,step reporting.IntermediateVerifierResult[R],next func(R)reporting.IntermediateVerifierResult[S],reserve func()func()) reporting.IntermediateVerifierResult[S] {
	return reporting.IntermediateVerifierResult[S]{
		Value: transformWithProducerJoin(executor, step.Value, func(value util.FutureValue[stepResult[R]]) *util.Future[stepResult[S]] {
			switch {
			case value.Failure != nil:
				return completedFuture(util.FutureValue[stepResult[S]]{Failure: value.Failure})
			case value.Result.IsLeft:
				return reporting.LeftVerifierResult[S](value.Result.Left).Value
			default:
				return next(value.Result.Right).Value
			}
		},reserve),
	}
}

// merge is EitherT.merge.
func merge(executor util.FutureExecutor, result reporting.IntermediateVerifierResult[reporting.VerifierResult]) *util.Future[reporting.VerifierResult] {
    return mergeWithProducerJoin(executor,result,nil)
}
func mergeWithProducerJoin(executor util.FutureExecutor,result reporting.IntermediateVerifierResult[reporting.VerifierResult],reserve func()func()) *util.Future[reporting.VerifierResult] {
	return mapFutureWithProducerJoin(executor, result.Value, func(res stepResult[reporting.VerifierResult]) reporting.VerifierResult {
		if res.IsLeft {
			return res.Left
		}
		return res.Right
	},reserve)
}

func asError(failure any) error {
	if err, ok := failure.(error); ok {
		return err
	}
	return fmt.Errorf("%v", failure)
}

// ---- logging (StrictLogging and conf/logback.xml) ----------------------------------------------

// rootLogLevel is the level of the logger GoVerifierRootLogger. Its zero value is INFO, the level of logback's root.
var rootLogLevel slog.LevelVar

// slogLevel maps logback's levels to slog. TRACE, which slog lacks, is the level used by the parser and type checker.
func slogLevel(level frontend.LogLevel) slog.Level {
	switch level {
	case frontend.LogLevelAll:
		return slog.Level(math.MinInt)
	case frontend.LogLevelTrace:
		return slog.LevelDebug - 4
	case frontend.LogLevelDebug:
		return slog.LevelDebug
	case frontend.LogLevelInfo:
		return slog.LevelInfo
	case frontend.LogLevelWarn:
		return slog.LevelWarn
	case frontend.LogLevelError:
		return slog.LevelError
	case frontend.LogLevelOff:
		return slog.Level(math.MaxInt)
	default:
		panic(util.NewLogicException("Logic error: unknown log level " + level.Name()))
	}
}

// logDebug evaluates msg only if the level is enabled, as StrictLogging's macros do.
func logDebug(msg func() string) {
	if slog.Default().Enabled(context.Background(), slog.LevelDebug) {
		slog.Debug(msg())
	}
}

const throwableKey = "throwable"

// logThrowable is logger.error(msg, throwable). A failed future does not retain the stack of its panic; stack is nil then.
func logThrowable(msg string, throwable any, stack []byte) {
	slog.Error(msg, throwableKey, fmt.Sprintf("%T: %v\n%s", throwable, throwable, stack))
}

// logbackHandler writes `%highlight(%msg%n)`, followed by the throwable if there is one.
type logbackHandler struct {
	out   io.Writer
	mu    *sync.Mutex
	attrs []slog.Attr
}

func (h *logbackHandler) Enabled(_ context.Context, level slog.Level) bool {
	return level >= rootLogLevel.Level()
}

func (h *logbackHandler) Handle(_ context.Context, record slog.Record) error {
	message, throwable := record.Message, ""
	add := func(attr slog.Attr) bool {
		if attr.Key == throwableKey {
			throwable = attr.Value.String()
		} else {
			message += " " + attr.String()
		}
		return true
	}
	for _, attr := range h.attrs {
		add(attr)
	}
	record.Attrs(add)
	color := reporting.LogbackOutputHighlighter{}.GetForegroundColorCode(logbackEvent(record.Level))

	h.mu.Lock()
	defer h.mu.Unlock()
	_, err := io.WriteString(h.out, "\033["+color+"m"+message+"\n\033[0;39m"+throwable)
	return err
}

func (h *logbackHandler) WithAttrs(attrs []slog.Attr) slog.Handler {
	return &logbackHandler{out: h.out, mu: h.mu, attrs: append(slices.Clip(h.attrs), attrs...)}
}

// WithGroup keeps attributes unqualified: the logback pattern has no notion of groups.
func (h *logbackHandler) WithGroup(string) slog.Handler { return h }

// logbackEvent is an ILoggingEvent reduced to its level.
type logbackEvent slog.Level

func (e logbackEvent) GetLevel() reporting.LogbackHighlighterLevel { return e }

// ToInt is ch.qos.logback.classic.Level.toInt.
func (e logbackEvent) ToInt() int32 {
	switch level := slog.Level(e); {
	case level >= slog.LevelError:
		return 40000
	case level >= slog.LevelWarn:
		return 30000
	case level >= slog.LevelInfo:
		return 20000
	case level >= slog.LevelDebug:
		return 10000
	default:
		return 5000
	}
}

// secondsSince is f"${(System.currentTimeMillis() - startMs) / 1000f}%.1f", which rounds half up.
func secondsSince(start time.Time) string {
	tenths := (time.Since(start).Milliseconds() + 50) / 100
	return fmt.Sprintf("%d.%d", tenths/10, tenths%10)
}

// ---- shutdown hooks (java.lang.Runtime) --------------------------------------------------------

var (
	shutdownMu         sync.Mutex
	shutdownHooks      []func()
	shutdownInProgress bool
	shutdownOnce       sync.Once
	shutdownSignals    sync.Once
)

// addShutdownHook is Runtime.addShutdownHook.
func addShutdownHook(hook func()) {
	shutdownSignals.Do(exitOnSignals)
	shutdownMu.Lock()
	defer shutdownMu.Unlock()
	if shutdownInProgress {
		panic(fmt.Errorf("Shutdown in progress"))
	}
	shutdownHooks = append(shutdownHooks, hook)
}

// exitOnSignals exits with the JVM's exit code 128+n on a termination signal, unless the process ignores that signal.
func exitOnSignals() {
	signals := make(chan os.Signal, 1)
	for _, s := range []os.Signal{syscall.SIGHUP, syscall.SIGINT, syscall.SIGTERM} {
		if !signal.Ignored(s) {
			signal.Notify(signals, s)
		}
	}
	go func() {
		if s, ok := (<-signals).(syscall.Signal); ok {
			Exit(128 + int(s))
		}
	}()
}

// Exit is sys.exit: it runs all shutdown hooks concurrently, waits for them and terminates the process. Further calls
// block until the process terminates.
func Exit(code int) {
	shutdownOnce.Do(func() {
		shutdownMu.Lock()
		shutdownInProgress = true
		hooks := shutdownHooks
		shutdownMu.Unlock()

		var running sync.WaitGroup
		for _, hook := range hooks {
			running.Add(1)
			go func() {
				defer running.Done()
				defer func() {
					if failure := recover(); failure != nil {
						fmt.Fprintf(os.Stderr, "Exception in shutdown hook: %v\n%s", failure, debug.Stack())
					}
				}()
				hook()
			}()
		}
		running.Wait()
		os.Exit(code)
	})
}
