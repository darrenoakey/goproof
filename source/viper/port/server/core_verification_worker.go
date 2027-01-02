// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/VerificationWorker.scala

package server

import (
	"fmt"
	"sort"
	"strings"
	"time"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	"gobra-direct/viper/silver"
	"gobra-direct/viper/server/core"
)

type ViperServerException interface {
	error
	Is_ViperServerException()
}
type ViperServerExceptionBase struct{ rt.Exception }

func (*ViperServerExceptionBase) Is_ViperServerException() {}

type ViperServerExceptionImpl struct{ ViperServerExceptionBase }

func NewViperServerException() ViperServerException {
	return &ViperServerExceptionImpl{ViperServerExceptionBase{rt.Exception{Throwable: rt.NewThrowable("viper.server.core.ViperServerException", "")}}}
}

type ViperServerWrongTypeException struct {
	ViperServerExceptionBase
	name string
}

func NewViperServerWrongTypeException(name string) *ViperServerWrongTypeException {
	return &ViperServerWrongTypeException{ViperServerExceptionBase{rt.Exception{Throwable: rt.NewThrowable("viper.server.core.ViperServerWrongTypeException", "")}}, name}
}
func (e *ViperServerWrongTypeException) Name() string { return e.name }
func (e *ViperServerWrongTypeException) String() string {
	return fmt.Sprintf("Verification backend (<: SilFrontend) `%s`.", e.name)
}
func (e *ViperServerWrongTypeException) Error() string { return e.String() }
func (*ViperServerWrongTypeException) ProductPrefix() string { return "ViperServerWrongTypeException" }
func (e *ViperServerWrongTypeException) ProductElements() []any { return []any{e.name} }

type ViperServerBackendNotFoundException struct {
	ViperServerExceptionBase
	name string
}

func NewViperServerBackendNotFoundException(name string) *ViperServerBackendNotFoundException {
	return &ViperServerBackendNotFoundException{ViperServerExceptionBase{rt.Exception{Throwable: rt.NewThrowable("viper.server.core.ViperServerBackendNotFoundException", "")}}, name}
}
func (e *ViperServerBackendNotFoundException) Name() string { return e.name }
func (e *ViperServerBackendNotFoundException) String() string {
	return fmt.Sprintf("Verification backend (<: SilFrontend) `%s` could not be found.", e.name)
}
func (e *ViperServerBackendNotFoundException) Error() string { return e.String() }
func (*ViperServerBackendNotFoundException) ProductPrefix() string {
	return "ViperServerBackendNotFoundException"
}
func (e *ViperServerBackendNotFoundException) ProductElements() []any { return []any{e.name} }

// The case class ViperEnvelope is declared in core_verification_worker_envelope.go.

type VerificationWorker struct {
	MessageStreamingTaskBase[struct{}, silver.Message]
	ViperPostBase
	command []string
	programId string
	program *silver.Program
	logger *logging.Logger
	config *ViperConfig
	executor VerificationExecutionContext

	backend *ViperBackend
}

func NewVerificationWorker(command []string, programId string, program *silver.Program, logger *logging.Logger, config *ViperConfig, executor VerificationExecutionContext) *VerificationWorker {
	w := &VerificationWorker{command: command, programId: programId, program: program, logger: logger, config: config, executor: executor}
	w.InitMessageStreamingTask(w, core.NewFutureTask[struct{}])
	return w
}

func (*VerificationWorker) Is_MessageReportingTask() {}
func (w *VerificationWorker) Logger() *logging.Logger { return w.logger }
func (w *VerificationWorker) Executor() VerificationExecutionContext { return w.executor }
func (w *VerificationWorker) EnqueueMessage2(msg silver.Message) {
	MessageReportingTask_EnqueueMessage2[struct{}](w, msg)
}
func (w *VerificationWorker) RegisterTaskEnd2(success bool) {
	MessageReportingTask_RegisterTaskEnd2[struct{}](w, success)
}

// BackendConstructor is a public constructor with the parameters (Reporter, Logger).
type BackendConstructor func(reporter silver.Reporter, logger *logging.Logger) any

var backendClasses = newBackendClasses()

func newBackendClasses() *rt.SyncMap[string, BackendConstructor] {
	m := rt.NewSyncMap[string, BackendConstructor]()
	m.Put("viper.silicon.SiliconFrontend", func(reporter silver.Reporter, logger *logging.Logger) any {
		return silicon.NewSiliconFrontend(reporter, logger)
	})
	registerCarbonBackendClass(m)
	return m
}

// RegisterBackendClass makes a custom backend class available under its JVM class name.
// Go cannot look classes up by name, so this registry is what Class.forName consults.
func RegisterBackendClass(clazzName string, constructor BackendConstructor) {
	backendClasses.Put(clazzName, constructor)
}

func (w *VerificationWorker) resolveCustomBackend(clazzName string, rep silver.Reporter) rt.Option[silver.SilFrontend] {
	instance := rt.None[any]()
	if constructor, ok := backendClasses.Lookup(clazzName); ok {
		instance = rt.Some(constructor(rep, w.logger))
	}
	if i, ok := instance.Unpack(); ok {
		if frontend, ok := i.(silver.SilFrontend); ok {
			return rt.Some(frontend)
		}
		panic(NewViperServerWrongTypeException(clazzName)) // instance.getClass.getName
	}
	panic(NewViperServerBackendNotFoundException(clazzName))
}

func (w *VerificationWorker) Run() {
	success := false
	rt.TryCatch(func() struct{} {
		command := w.command
		switch {
		case len(command) >= 1 && command[0] == "silicon":
			args := command[1:]
			w.logger.Info("Creating new Silicon verification backend.")
			w.newBackend("silicon", silicon.NewSiliconFrontend(NewActorReporter(w, "silicon"), w.logger))
			w.backend.Execute(args)
			success = true
		case len(command) >= 1 && command[0] == "carbon":
			args := command[1:]
			w.logger.Info("Creating new Carbon verification backend.")
			w.newBackend("carbon", newCarbonBackendFrontend(NewActorReporter(w, "carbon"), w.logger))
			w.backend.Execute(args)
			success = true
		case len(command) >= 2 && command[0] == "custom":
			custom, args := command[1], command[2:]
			w.logger.Info(fmt.Sprintf("Creating new verification backend based on class %s.", custom))
			w.newBackend(custom, w.resolveCustomBackend(custom, NewActorReporter(w, custom)).Get())
			w.backend.Execute(args)
			success = true
		default:
			// The original passes "You need to specify the verification backend, e.g., `silicon [args]`" as a format
			// argument. As the message has no placeholder, that text is never logged.
			w.logger.Error(fmt.Sprintf("invalid arguments: %s", rt.Str(command)))
		}
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		if isInterruptedException(e) || isClosedByInterruptException(e) {
			return struct{}{}, true
		}
		w.EnqueueMessage2(silver.NewExceptionReport(e))
		for _, stackTrace := range rt.StackTraceOf(e) {
			className, methodName, lineNumber := splitStackFrame(stackTrace)
			w.logger.Error(className + "  " + methodName + " " + lineNumber)
		}
		backend := "<null>"
		if w.backend != nil {
			backend = w.backend.String()
		}
		w.logger.Error(fmt.Sprintf("Creation or execution of the verification backend %s resulted in an exception.", backend), e)
		return struct{}{}, true
	}, nil)
	if success {
		w.logger.Info(fmt.Sprintf("The command `%s` has been executed.", strings.Join(w.command, " ")))
		w.RegisterTaskEnd2(true)
	} else {
		w.logger.Error(fmt.Sprintf("The command `%s` resulted in an exception.", strings.Join(w.command, " ")))
		w.RegisterTaskEnd2(false)
	}
}

// newBackend assigns a new ViperBackend that observes interrupts of this task, i.e. of the current thread in Java.
func (w *VerificationWorker) newBackend(backendName string, frontend silver.SilFrontend) {
	w.backend = NewViperBackend(backendName, frontend, w.programId, w.program, w.config.DisablePlugins().Apply())
	if thread := core.TaskInterruptState(w.FutureTask()); thread != nil {
		w.backend.thread = thread
	}
}

// splitStackFrame splits a frame "pkg.(*Class).Method(file.go:12)" of rt.StackTraceOf.
func splitStackFrame(frame string) (className, methodName, lineNumber string) {
	function := frame
	if i := strings.LastIndexByte(frame, '('); i >= 0 {
		function = frame[:i]
		location := strings.TrimSuffix(frame[i+1:], ")")
		lineNumber = location[strings.LastIndexByte(location, ':')+1:]
	}
	i := strings.LastIndexByte(function, '.')
	if i < 0 {
		return "", function, lineNumber
	}
	return function[:i], function[i+1:], lineNumber
}

func (w *VerificationWorker) Call() struct{} {
	w.Run()
	return struct{}{}
}

// ViperBackend verifies `_ast` using `_frontend` when calling `execute`.
// Note that we wrap `_frontend` in this way to support custom backends (which are instances of `SilFrontend`).
type ViperBackend struct {
	backendName string
	frontend_ silver.SilFrontend
	programId string
	ast_ *silver.Program
	disablePlugins bool

	// ProgramSubmitter that sends program to viper-data-collection API if _frontend.config.submitForEvaluation enabled
	submitter *viperServerProgramSubmitter
	// thread is the interrupt state of Thread.currentThread()
	thread *core.VerificationInterrupt
}

// NewViperBackend has the original default disablePlugins = false.
func NewViperBackend(backendName string, frontend_ silver.SilFrontend, programId string, ast_ *silver.Program, disablePlugins bool) *ViperBackend {
	b := &ViperBackend{backendName: backendName, frontend_: frontend_, programId: programId, ast_: ast_, disablePlugins: disablePlugins, thread: core.NewVerificationInterrupt()}
	b.submitter = b.initSubmitter()
	return b
}

func (b *ViperBackend) BackendName() string { return b.backendName }

func (b *ViperBackend) String() string {
	if b.frontend_.Verifier() == nil {
		return fmt.Sprintf("ViperBackend( %s /with uninitialized verifier/ )", strings.TrimSuffix(rt.ScalaClassName(b.frontend_), "Impl"))
	}
	return fmt.Sprintf("ViperBackend( %s )", b.frontend_.Verifier().Name())
}

// Execute runs the backend verification functionality.
func (b *ViperBackend) Execute(args []string) {
	// the architecture is as follows:
	// First, plugins can transform the AST (via their `beforeVerify` methods).
	// Then, caching operates on the AST that would be sent to the verifier for verification. Caching turns methods
	// for which a cache hit exists into abstract methods. The resulting AST is then sent to the verifier.
	// Afterwards, the caching postprocessing happens: The verification results reported by the verifier are added to
	// the cache and are combined with the verification results obtained from the cache for cached methods.
	// As the last step, the combined verification results are handed to the plugins (as `mapVerificationResult`) to
	// back-translate the errors according to the transformation they performed in `beforeVerify`.
	//
	// Caching is thus transparent to clients of ViperServer and in particular plugins. Additionally, plugins creating
	// multiple methods benefit from partial caching: Imagine a termination plugin that creates additional methods to
	// check termination. For small modifications to the input programs, a method might have changed (and thus lead to
	// a cache miss) but as long long as the method checking for termination stays the same, the termination check might
	// still be cached.
	//
	// Note however that the `cached` flag for verification errors is best effort: Since caching is (almost) transparent
	// to plugins, it might sometimes not be possible for a plugin to correctly set the cache flag. E.g., the refute
	// plugin can see the cached flag for assertion failures when mapping the verification results. Since it's not
	// aware which errors belong to which member, the plugin cannot set the `cached` flag for refute errors, i.e.
	// verification errors that were expected but did not occur.
	overallResult := rt.TryCatch(func() silver.VerificationResult {
		// `initialize` starts the verifier and thereby its prover processes. It runs inside this
		// `try` such that the provers are stopped even if a later initialization step fails or the
		// job is cancelled (i.e. this thread is interrupted) during initialization:
		b.initialize(args)
		res := func() rt.Either[[]silver.AbstractError, silver.VerificationResult] {
			filtered := b.filter(b.ast_)
			if filtered.IsLeft() {
				return rt.Left[[]silver.AbstractError, silver.VerificationResult](filtered.LeftGet())
			}
			before := b.beforeVerify(filtered.RightGet())
			if before.IsLeft() {
				return rt.Left[[]silver.AbstractError, silver.VerificationResult](before.LeftGet())
			}
			innerProgram := before.RightGet()
			stats := silver.NewStatisticsReport(len(innerProgram.Methods()),
				len(innerProgram.Functions()),
				len(innerProgram.Predicates()),
				len(innerProgram.Domains()),
				len(innerProgram.Fields()))
			b.frontend_.Reporter().Report(stats)
			cachingResult := b.caching(innerProgram)
			verified := b.verification(cachingResult.TransformedProgram())
			if verified.IsLeft() {
				return verified
			}
			combinedVerificationResult := b.postCaching(cachingResult, verified.RightGet())
			mappedVerificationResult := b.mapVerificationResult(innerProgram, combinedVerificationResult)
			return rt.Right[[]silver.AbstractError](mappedVerificationResult)
		}()
		return b.turnEitherIntoVerificationResult(res)
	}, nil, func() {
		b.stop()
		b.submitter.Submit()
	})

	b.finish(overallResult)
}

// initialize initializes frontend such that the associated verifier is ready for verification.
func (b *ViperBackend) initialize(args []string) {
	// --ignoreFile is not enough as Silicon still tries to parse the provided filepath unless
	// the following dummy file is used instead (see Silicon issue #552):
	argsWithDummyFilename := rt.Append(args, "--ignoreFile", silicon.SiliconObj.DummyInputFilename())
	b.frontend_.SetStartTime()
	b.frontend_.SetVerifier(b.frontend_.CreateVerifier(strings.Join(argsWithDummyFilename, " ")))

	if !b.frontend_.Prepare(argsWithDummyFilename) {
		return
	}
	// Initialize plugins based on the configuration that was just created from the passed arguments.
	b.frontend_.ResetPlugins()
	b.frontend_.Init(b.frontend_.Verifier())

	b.submitter.SetArgs(args)
}

func (b *ViperBackend) filter(input *silver.Program) rt.Either[[]silver.AbstractError, *silver.Program] {
	if b.disablePlugins {
		return rt.Right[[]silver.AbstractError](input)
	}
	inputPlugin, ok := b.frontend_.Plugins().BeforeMethodFilter(input).Unpack()
	if !ok {
		return rt.Left[[]silver.AbstractError, *silver.Program](b.frontend_.Plugins().Errors())
	}
	// Filter program according to command-line arguments.
	filteredProgram := inputPlugin
	if config := b.frontend_.Config(); config != nil {
		if names, ok := config.Select().ToOption().Unpack(); ok {
			namesSet := rt.SetOf(rt.JavaSplit(names, ",")...)
			chopped := silver.PluginAwareChopper.Chop(inputPlugin,
				rt.Some(func(m silver.Member) bool { return namesSet.Contains(m.Name()) }),
				rt.Some(1),
				silver.Default)
			if len(chopped) == 0 {
				b.frontend_.Reporter().Report(silver.NewWarningsDuringTypechecking([]*silver.TypecheckerWarning{
					silver.NewTypecheckerWarning("No members were selected.", inputPlugin.Pos())}))
				filteredProgram = silver.NewProgram(nil, nil, nil, nil, nil, nil, inputPlugin.Pos(), inputPlugin.Info(), inputPlugin.ErrT())
			} else {
				filteredProgram = chopped[0]
			}
		}
	}
	return rt.Right[[]silver.AbstractError](filteredProgram)
}

type CachingResult struct {
	transformedProgram *silver.Program
	cachedErrors []silver.VerificationError
}

func NewCachingResult(transformedProgram *silver.Program, cachedErrors []silver.VerificationError) *CachingResult {
	return &CachingResult{transformedProgram: transformedProgram, cachedErrors: cachedErrors}
}
func (c *CachingResult) TransformedProgram() *silver.Program { return c.transformedProgram }
func (c *CachingResult) CachedErrors() []silver.VerificationError { return c.cachedErrors }
func (*CachingResult) ProductPrefix() string { return "CachingResult" }
func (c *CachingResult) ProductElements() []any { return []any{c.transformedProgram, c.cachedErrors} }

func (b *ViperBackend) caching(input *silver.Program) *CachingResult {
	if b.frontend_.Config().DisableCaching().Apply() {
		// NOP
		return NewCachingResult(input, nil)
	}

	transformed_prog, cached_results := ViperCache.ApplyCache(b.backendName, b.programId, input)

	// collect and report errors
	var all_cached_errors []silver.VerificationError
	for _, result := range cached_results {
		cached_errors := result.Verification_errors()
		if len(cached_errors) == 0 {
			b.frontend_.Reporter().Report(
				silver.CachedEntityMessageObj.Apply(b.frontend_.GetVerifierName(), result.Method(), silver.Success))
		} else {
			all_cached_errors = append(all_cached_errors, cached_errors...)
			b.frontend_.Reporter().Report(
				silver.CachedEntityMessageObj.Apply(b.frontend_.GetVerifierName(), result.Method(), silver.NewFailure(rt.Up[silver.AbstractError](cached_errors))))
		}
	}

	methodsToVerify := methodsWithBody(transformed_prog)
	b.frontend_.Logger().Debug("Retrieved data from cache..." +
		fmt.Sprintf(" cachedErrors: %s;", rt.MkString(rt.Map1(all_cached_errors, func(e silver.VerificationError) string { return e.LoggableMessage() }), "ListBuffer(", ", ", ")")) +
		fmt.Sprintf(" cachedMethods: %s;", rt.Str(rt.Map1(cached_results, func(r *CacheResult) string { return r.Method().Name() }))) +
		fmt.Sprintf(" methodsToVerify: %s.", rt.Str(rt.Map1(methodsToVerify, func(m *silver.Method) string { return m.Name() }))))
	b.frontend_.Logger().Trace(fmt.Sprintf("The cached program is equivalent to: \n%s", rt.Str(transformed_prog)))

	return NewCachingResult(transformed_prog, all_cached_errors)
}

// methodsWithBody is program.methods.filter(_.body.isDefined).
func methodsWithBody(program *silver.Program) []*silver.Method {
	var methods []*silver.Method
	for _, m := range program.Methods() {
		if m.Body().IsDefined() {
			methods = append(methods, m)
		}
	}
	return methods
}

func (b *ViperBackend) beforeVerify(input *silver.Program) rt.Either[[]silver.AbstractError, *silver.Program] {
	if b.disablePlugins {
		return rt.Right[[]silver.AbstractError](input)
	}
	if programPlugin, ok := b.frontend_.Plugins().BeforeVerify(input).Unpack(); ok {
		return rt.Right[[]silver.AbstractError](programPlugin)
	}
	return rt.Left[[]silver.AbstractError, *silver.Program](b.frontend_.Plugins().Errors())
}

func (b *ViperBackend) verification(input *silver.Program) rt.Either[[]silver.AbstractError, silver.VerificationResult] {
	return rt.Right[[]silver.AbstractError](b.frontend_.Verifier().Verify(input))
}

func (b *ViperBackend) mapVerificationResult(input *silver.Program, result silver.VerificationResult) silver.VerificationResult {
	if b.disablePlugins {
		return result
	}
	return b.frontend_.Plugins().MapVerificationResult(input, result)
}

func (b *ViperBackend) postCaching(cachingResult *CachingResult, verificationResult silver.VerificationResult) silver.VerificationResult {
	if b.frontend_.Config().DisableCaching().Apply() {
		// NOP
		return verificationResult
	}

	astAfterApplyingCache := cachingResult.TransformedProgram()
	methodsToVerify := methodsWithBody(astAfterApplyingCache)

	meth_to_err_map := rt.Map1(methodsToVerify, func(m *silver.Method) rt.Tuple2[*silver.Method, rt.Option[[]silver.AbstractVerificationError]] {
		// Results come back irrespective of program Member.
		var cacheable_errors rt.Option[[]silver.AbstractVerificationError]
		switch v := verificationResult.(type) {
		case *silver.Failure:
			cacheable_errors = b.getMethodSpecificErrors(m, v.Errors())
			b.frontend_.Logger().Debug(fmt.Sprintf("getMethodSpecificErrors returned %s", rt.Str(cacheable_errors)))
		case *silver.SuccessT:
			cacheable_errors = rt.Some([]silver.AbstractVerificationError{})
		default:
			panic(rt.NewMatchError(verificationResult))
		}
		return rt.T2(m, cacheable_errors)
	})

	// Check that the mapping from errors to methods is not messed up
	// (otherwise it is unsafe to cache the results)
	var all_errors_in_file []silver.AbstractError
	for _, entry := range meth_to_err_map {
		if errs, ok := entry.F2.Unpack(); ok {
			all_errors_in_file = append(all_errors_in_file, rt.Up[silver.AbstractError](errs)...)
		}
	}
	var update_cache_criterion bool
	switch v := verificationResult.(type) {
	case *silver.SuccessT:
		update_cache_criterion = len(all_errors_in_file) == 0
	case *silver.Failure:
		// FIXME find a better sorting criterion
		update_cache_criterion = rt.Equal(sortByHashCode(v.Errors()), sortByHashCode(all_errors_in_file))
	default:
		panic(rt.NewMatchError(verificationResult))
	}

	if update_cache_criterion {
		// update cache
		for _, entry := range meth_to_err_map {
			m, cacheable_errors := entry.F1, entry.F2
			b.frontend_.Logger().Debug(fmt.Sprintf("Obtained cacheable errors: %s", rt.Str(cacheable_errors)))

			if cacheable_errors.IsDefined() {
				entries := ViperCache.Update2(b.backendName, b.programId, m, astAfterApplyingCache, cacheable_errors.Get())
				if len(entries) > 0 {
					b.frontend_.Logger().Trace(fmt.Sprintf("Storing new entry in cache for method '%s' and backend '%s': %s. Other entries for this method: (%s)", m.Name(), b.backendName, rt.Str(entries[0]), rt.Str(entries[1:])))
				} else {
					b.frontend_.Logger().Trace(fmt.Sprintf("Storing new entry in cache for method '%s' and backend '%s' FAILED.", m.Name(), b.backendName))
				}
			}
		}
	} else {
		b.frontend_.Logger().Warn(fmt.Sprintf("Inconsistent error splitting; no cache update for this verification attempt with ProgramID %s.", b.programId))
	}

	// Write cache to file at the end of a verification run
	ViperCache.WriteToFile()

	// combine errors:
	if len(cachingResult.CachedErrors()) == 0 {
		return verificationResult // verificationResult remains unchanged as the cached errors (which are none) do not change the outcome
	}
	cachedErrors := rt.Up[silver.AbstractError](cachingResult.CachedErrors())
	switch v := verificationResult.(type) {
	case *silver.Failure:
		return silver.NewFailure(rt.Concat(v.Errors(), cachedErrors))
	case *silver.SuccessT:
		return silver.NewFailure(cachedErrors)
	default:
		panic(rt.NewMatchError(verificationResult))
	}
}

// sortByHashCode is errors.sortBy(ae => ae.hashCode()), which is stable.
func sortByHashCode(errors []silver.AbstractError) []silver.AbstractError {
	sorted := append([]silver.AbstractError{}, errors...)
	sort.SliceStable(sorted, func(i, j int) bool { return rt.Hash(sorted[i]) < rt.Hash(sorted[j]) })
	return sorted
}

// LA Jan 5 2023: unclear whether this is necessary at all. SilFrontend neither calls start nor stop on the verifier and
// ViperBackend used to call only stop in the past.

// stop stops the verifier and thereby destroys its prover processes.
//
// The teardown must complete even for a cancelled job: cancellation interrupts this thread (see
// `JobActor.interrupt`), and a still-pending interrupt would make the first blocking teardown
// step (e.g. `Process.waitFor` on a destroyed prover, or awaiting the termination of Silicon's
// verifier pool) throw `InterruptedException` and abandon the teardown half-way, leaking the
// remaining prover processes. Hence, the interrupt flag is cleared for the duration of the
// teardown and restored afterwards; an interrupt arriving during the teardown itself is handled
// by retrying it once (the individual teardown steps are idempotent).
func (b *ViperBackend) stop() {
	interruptPending := b.thread.Interrupted()
	rt.TryCatch(func() struct{} {
		// `initialize` might have failed before creating a verifier:
		verifier := b.frontend_.Verifier()
		if verifier != nil {
			rt.TryCatch(func() struct{} {
				verifier.Stop()
				return struct{}{}
			}, func(e error) (struct{}, bool) {
				if !isInterruptedException(e) {
					return struct{}{}, false
				}
				interruptPending = true
				b.thread.Interrupted() // clear the flag again before retrying
				verifier.Stop()
				return struct{}{}, true
			}, nil)
		}
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		if !isNonFatal(e) {
			return struct{}{}, false
		}
		b.frontend_.Logger().Error("stopping the verification backend failed; prover processes might have been leaked", e)
		return struct{}{}, true
	}, func() {
		if interruptPending {
			b.thread.Interrupt()
		}
	})
}

// isNonFatal is scala.util.control.NonFatal. The virtual machine errors it excludes besides
// these classes abort a Go program and are never recovered.
func isNonFatal(e error) bool {
	return !isInterruptedException(e) &&
		!isJavaException(e, "java.lang.StackOverflowError") &&
		!isJavaException(e, "java.lang.OutOfMemoryError") &&
		!isJavaException(e, "java.lang.ThreadDeath") &&
		!isJavaException(e, "java.lang.LinkageError") &&
		!isJavaException(e, "java.lang.NoClassDefFoundError") &&
		!isJavaException(e, "java.lang.UnsatisfiedLinkError")
}

func (b *ViperBackend) finish(verificationResult silver.VerificationResult) {
	finishedResult := verificationResult
	if !b.disablePlugins {
		finishedResult = b.frontend_.Plugins().BeforeFinish(verificationResult)
	}
	members := strings.Join(rt.Map1(b.ast_.Members(), func(m silver.Member) string { return m.Name() }), ", ")
	switch f := finishedResult.(type) {
	case *silver.SuccessT:
		b.frontend_.Logger().Debug(fmt.Sprintf("Verification successful (members: %s)", members))
		b.frontend_.Reporter().Report(silver.NewOverallSuccessMessage(b.frontend_.GetVerifierName(), time.Now().UnixMilli()-b.frontend_.StartTime()))
		// TODO: Think again about where to detect and trigger SymbExLogging
	case *silver.Failure:
		// Cached errors will be reported as soon as they are retrieved from the cache.
		errors := strings.Join(rt.Map1(f.Errors(), func(e silver.AbstractError) string { return e.ReadableMessage() }), "\n")
		b.frontend_.Logger().Debug(fmt.Sprintf("Verification has failed (errors: %s; members: %s)", errors, members))
		b.frontend_.Reporter().Report(silver.NewOverallFailureMessage(b.frontend_.GetVerifierName(), time.Now().UnixMilli()-b.frontend_.StartTime(), f))
	default:
		panic(rt.NewMatchError(finishedResult))
	}
}

// getMethodSpecificErrors tries to determine which of the given errors are caused by the given method.
// If an error's scope field is set, this information is used.
// Otherwise, if both the given method and the error have line/column position information, we calculate if the error's
// position is inside the method.
// If at least one error has no scope set and no position, or the method's position is not set, we cannot determine
// if the error belongs to the method and return None.
func (b *ViperBackend) getMethodSpecificErrors(m *silver.Method, errors []silver.AbstractError) rt.Option[[]silver.AbstractVerificationError] {
	methodPos := rt.None[rt.Tuple2[int, int]]()
	if sp, ok := m.Pos().(*silver.SourcePosition); ok {
		// Only the line component matters (not the column) since,
		// in Viper, each method must be declared on a new line.
		methodPos = rt.Some(rt.T2(sp.Start().Line(), sp.End().Get().Line()))
	}
	result := []silver.AbstractVerificationError{}

	for _, err := range errors {
		switch e := err.(type) {
		case silver.AbstractVerificationError:
			if scope, ok := e.Scope().Unpack(); ok {
				if rt.Equal(scope, m) {
					result = append(result, e)
				}
				continue
			}
			pos, ok := e.Pos().(silver.HasLineColumn)
			if !ok {
				return rt.None[[]silver.AbstractVerificationError]()
			}
			errorPos := pos.Line()
			if methodPos.IsEmpty() {
				return rt.None[[]silver.AbstractVerificationError]()
			}
			// The position of the error is used to determine to which Method it belongs.
			if methodPos.Get().F1 <= errorPos && errorPos <= methodPos.Get().F2 {
				result = append(result, e)
			}
		case *silver.AbortedExceptionally:
			b.frontend_.Logger().Debug("Backend aborted exceptionally - this error is not attributed to any program member", rt.AsError(e.Cause()))
			return rt.None[[]silver.AbstractVerificationError]()
		default:
			panic(rt.NewException("Error with unexpected type found: " + rt.Str(err)))
		}
	}
	return rt.Some(result)
}

func (*ViperBackend) turnEitherIntoVerificationResult(input rt.Either[[]silver.AbstractError, silver.VerificationResult]) silver.VerificationResult {
	if input.IsLeft() {
		return silver.NewFailure(input.LeftGet())
	}
	return input.RightGet()
}

// viperServerProgramSubmitter is the anonymous subclass of ViperProgramSubmitter created by initSubmitter.
type viperServerProgramSubmitter struct{ *silver.ViperProgramSubmitter }

func (*viperServerProgramSubmitter) OriginalFrontend() string { return "ViperServer" }

func (b *ViperBackend) initSubmitter() *viperServerProgramSubmitter {
	s := &viperServerProgramSubmitter{silver.NewViperProgramSubmitter(b.frontend_)}
	s.InitSelf(s) // dispatch to the override
	s.SetProgram(b.ast_)
	return s
}
