// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/Silicon.scala

package silicon

import (
	"fmt"
	"strings"
	"time"
	"unicode"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// The values of BuildInfo.gitRevision and BuildInfo.gitBranch. Upstream, build.sbt generates them from
// `git status --porcelain=v2 --branch`; here the linker sets them (-ldflags "-X ..."). As upstream, they are
// empty strings if the information is not available.
var (
	buildInfoGitRevision string
	buildInfoGitBranch   string
)

// BuildInfoT: object BuildInfo, generated upstream by the BuildInfoPlugin from the settings in build.sbt
type BuildInfoT struct{ _ byte }

var BuildInfo = &BuildInfoT{}

func (*BuildInfoT) ProjectName() string    { return "Silicon" }
func (*BuildInfoT) ProjectVersion() string { return "1.1-SNAPSHOT" }
func (*BuildInfoT) GitRevision() string    { return buildInfoGitRevision }
func (*BuildInfoT) GitBranch() string      { return buildInfoGitBranch }

// SiliconObjT: object Silicon
type SiliconObjT struct {
	name          string
	buildRevision string
	buildBranch   string
	buildVersion  rt.Option[string]
	version       string
	copyright     string
	dependencies  []silver.Dependency
}

var SiliconObj = newSiliconObj()

func newSiliconObj() *SiliconObjT {
	x := &SiliconObjT{}
	x.name = BuildInfo.ProjectName()

	x.buildRevision = BuildInfo.GitRevision()
	x.buildBranch = BuildInfo.GitBranch()

	if x.buildRevision == "" && x.buildBranch == "" {
		x.buildVersion = rt.None[string]()
	} else if x.buildBranch == "master" {
		x.buildVersion = rt.Some(x.buildRevision)
	} else {
		x.buildVersion = rt.Some(fmt.Sprintf("%s@%s", x.buildRevision, x.buildBranch))
	}

	x.version = BuildInfo.ProjectVersion() + x.buildVersion.Fold(
		func() string { return "" },
		func(v string) string { return fmt.Sprintf(" (%s)", v) })

	x.copyright = "(c) Copyright ETH Zurich 2012 - 2026"
	x.dependencies = rt.Up[silver.Dependency](rt.Concat(Z3ProverStdIOObj.Dependencies(), Cvc5ProverStdIOObj.Dependencies()))
	return x
}

func (x *SiliconObjT) Name() string                    { return x.name }
func (x *SiliconObjT) BuildRevision() string           { return x.buildRevision }
func (x *SiliconObjT) BuildBranch() string             { return x.buildBranch }
func (x *SiliconObjT) BuildVersion() rt.Option[string] { return x.buildVersion }
func (x *SiliconObjT) Version() string                 { return x.version }
func (x *SiliconObjT) Copyright() string               { return x.copyright }
func (x *SiliconObjT) Dependencies() []silver.Dependency {
	return x.dependencies
}

// OptionsFromScalaTestConfigMap: def optionsFromScalaTestConfigMap(configMap: collection.Map[String, Any]): Seq[String]
func (*SiliconObjT) OptionsFromScalaTestConfigMap(configMap rt.Map[string, any]) []string {
	return rt.FlatMap(configMap.Entries(), func(kv rt.Tuple2[string, any]) []string {
		k, v := kv.F1, kv.F2
		if unicode.IsUpper(rt.Head([]rune(k))) {
			return []string{fmt.Sprintf("-%s=%s", k, rt.Str(v))}
		}
		kStr := fmt.Sprintf("--%s", k)
		vStr := rt.Str(v)

		switch strings.ToLower(vStr) {
		case "true", "false":
			return []string{kStr}
		default:
			return []string{kStr, vStr}
		}
	})
}

// DummyInputFilename: val dummyInputFilename
func (*SiliconObjT) DummyInputFilename() string {
	return "dummy-file-to-prevent-cli-parser-from-complaining-about-missing-file-name.silver"
}

// FromPartialCommandLineArguments: def fromPartialCommandLineArguments(args: Seq[String], reporter: Reporter,
// debugInfo: Seq[(String, Any)] = Nil): Silicon
func (x *SiliconObjT) FromPartialCommandLineArguments(args []string, reporter silver.Reporter, debugInfo []rt.Tuple2[string, any]) *Silicon {
	silicon := NewSilicon(reporter, debugInfo)

	silicon.ParseCommandLine(rt.Append(args, x.DummyInputFilename()))

	return silicon
}

// Silicon: class Silicon(val reporter: Reporter, private var debugInfo: Seq[(String, Any)] = Nil)
// extends SilVerifier with LazyLogging
type Silicon struct {
    sourceDirect *sourceDirectSiliconVerifierOwner
	reporter  silver.Reporter
	debugInfo []rt.Tuple2[string, any]
	logger    rt.Lazy[*logging.Logger]

	name         string
	version      string
	buildVersion string
	copyright    string
	dependencies []silver.Dependency

	config_    *Config
	symbExLog_ SymbExLogger[MemberSymbExLogger]

	lifetimeState LifetimeState
	verifier      DefaultMainVerifier
    scopedTerminal *scopedNativeSiliconTerminal

	startTime     int64
	elapsedMillis int64
}

func NewSilicon(reporter silver.Reporter, debugInfo []rt.Tuple2[string, any]) *Silicon {
	return &Silicon{
		reporter:      reporter,
		debugInfo:     debugInfo,
		name:          SiliconObj.Name(),
		version:       SiliconObj.Version(),
		buildVersion:  SiliconObj.BuildVersion().GetOrElse(func() string { return "<unknown-build-version>" }),
		copyright:     SiliconObj.Copyright(),
		dependencies:  SiliconObj.Dependencies(),
		lifetimeState: Instantiated,
	}
}

// NewSilicon2: def this(debugInfo: Seq[(String, Any)]) = this(StdIOReporter(), debugInfo)
func NewSilicon2(debugInfo []rt.Tuple2[string, any]) *Silicon {
	return NewSilicon(silver.NewStdIOReporter("stdout_reporter", true), debugInfo)
}

// NewSilicon3: def this() = this(StdIOReporter(), Nil)
func NewSilicon3() *Silicon {
	return NewSilicon(silver.NewStdIOReporter("stdout_reporter", true), nil)
}

func (*Silicon) Is_Verifier()                        {}
func (x *Silicon) Reporter() silver.Reporter         { return x.reporter }
func (x *Silicon) Name() string                      { return x.name }
func (x *Silicon) Version() string                   { return x.version }
func (x *Silicon) BuildVersion() string              { return x.buildVersion }
func (x *Silicon) Copyright() string                 { return x.copyright }
func (x *Silicon) Dependencies() []silver.Dependency { x.requireOrdinarySiliconProjection(); return x.dependencies }

// Signature is inherited from the trait Verifier.
func (x *Silicon) Signature() string { return silver.Verifier_Signature(x) }

// Logger is the protected lazy val logger of LazyLogging.
func (x *Silicon) Logger() *logging.Logger {
    x.requireOrdinarySiliconProjection()
	return x.logger.Get(func() *logging.Logger { return logging.GetLogger("viper.silicon.Silicon") })
}

// Config: final def config = _config
func (x *Silicon) Config() *Config { return x.config_ }

// SymbExLog: final def symbExLog = _symbExLog
func (x *Silicon) SymbExLog() SymbExLogger[MemberSymbExLogger] { return x.symbExLog_ }

// SetSymbExLog: final def symbExLog_=(log: SymbExLogger[_ <: MemberSymbExLogger])
func (x *Silicon) SetSymbExLog(log SymbExLogger[MemberSymbExLogger]) { x.requireOrdinarySiliconProjection(); x.symbExLog_ = log }

// LifetimeState: private sealed trait LifetimeState
type LifetimeState interface{ Is_LifetimeState() }

// LifetimeStateObjT: private object LifetimeState
type LifetimeStateObjT struct{ _ byte }

var LifetimeStateObj = &LifetimeStateObjT{}

type InstantiatedT struct{ _ byte }
type ConfiguredT struct{ _ byte }
type StartedT struct{ _ byte }
type RunningT struct{ _ byte }

func (*InstantiatedT) Is_LifetimeState() {}
func (*ConfiguredT) Is_LifetimeState()   {}
func (*StartedT) Is_LifetimeState()      {}
func (*RunningT) Is_LifetimeState()      {}

var (
	Instantiated = &InstantiatedT{}
	Configured   = &ConfiguredT{}
	Started      = &StartedT{}
	Running      = &RunningT{}
)

// ParseCommandLine: def parseCommandLine(args: Seq[String]): Unit
func (x *Silicon) ParseCommandLine(args []string) {
    x.requireOrdinarySiliconProjection()
	rt.Assert(rt.Same(x.lifetimeState, Instantiated), func() string { return "Silicon can only be configured once" })
	x.lifetimeState = Configured

	x.config_ = NewConfig(args)
	if !x.Config().Exit() {
		x.symbExLog_ = SymbExLoggerObj.OfConfig2(x.config_, x.reporter)
	}
}

// DebugInfo: def debugInfo(debugInfo: Seq[(String, Any)]): Unit
func (x *Silicon) DebugInfo(debugInfo []rt.Tuple2[string, any]) { x.requireOrdinarySiliconProjection(); x.debugInfo = debugInfo }

// Start: def start(): Unit
//
// Start Silicon.
// Can throw a org.rogach.scallop.exceptions.ScallopResult if command-line
// parsing failed, or if --help or --version were supplied.
func (x *Silicon) Start() {
    x.requireOrdinarySiliconProjection()
	rt.Assert(rt.Same(x.lifetimeState, Configured), func() string {
		return "Silicon must be configured before it can be initialized, and it can only be initialized once"
	})

	x.lifetimeState = Started

	x.setLogLevelsFromConfig()

	if x.Config().IsDependencyAnalysisEnabled() {
		x.verifier = NewDependencyAnalysisAwareMainVerifier(x.Config(), x.reporter, x.SymbExLog())
	} else {
		x.verifier = NewDefaultMainVerifier(x.Config(), x.reporter, x.SymbExLog())
	}
	x.verifier.Start()
}

// reset: private def reset(): Unit
func (x *Silicon) reset() {
    x.requireOrdinarySiliconProjection()
	rt.Assert(rt.Same(x.lifetimeState, Started) || rt.Same(x.lifetimeState, Running), func() string {
		return "Silicon must be started before it can be reset"
	})

	x.startTime = 0
	x.elapsedMillis = 0

	x.verifier.Reset()
}

// Stop: def stop(): Unit
func (x *Silicon) Stop() {
    x.requireOrdinarySiliconProjection()
	if x.verifier != nil {
		x.verifier.Stop()
	}
	if x.SymbExLog() != nil {
		x.SymbExLog().Close()
	}
    if x.scopedTerminal!=nil{x.scopedTerminal.nativeStopReturned=true}
}

// Verify: def verify(program: ast.Program): SilVerificationResult
//
// Verifies a given SIL program and returns a sequence of verification errors.
//
// @param program The program to be verified.
// @return The verification result.
func (x *Silicon) Verify(program *silver.Program) silver.VerificationResult {
    x.requireOrdinarySiliconProjection()
	return x.Verify2(program, []*silver.SilverCfg{})
}

// siliconTimeoutException stands for java.util.concurrent.TimeoutException, thrown by Future.get.
type siliconTimeoutException struct{ rt.Throwable }

// siliconFuture is the java.util.concurrent.Future of the verification task in Verify2.
type siliconFuture struct {
	done     chan struct{}
	failures []*Failure
	err      error
}

// siliconSubmit runs call on its own goroutine, which stands for the single thread of
// Executors.newSingleThreadExecutor(). There is only ever one task, hence the goroutine ends with it, and
// shutdown()/shutdownNow() have nothing left to do: a goroutine cannot be interrupted, and a task that has
// timed out ends when Silicon.stop terminates its provers.
func siliconSubmit(call func() []*Failure) *siliconFuture {
	future := &siliconFuture{done: make(chan struct{})}
	go func() {
		defer close(future.done)
		future.failures, future.err = rt.Try(call)
	}()
	return future
}

// Get is Future.get(): the exception of the task is thrown wrapped in an ExecutionException.
func (f *siliconFuture) Get() []*Failure {
	<-f.done
	if f.err != nil {
		wrapped := &reportingExecutionException{rt.NewThrowable("java.util.concurrent.ExecutionException", rt.Str(f.err))}
		wrapped.Cause = f.err
		panic(wrapped)
	}
	return f.failures
}

// GetWithin is Future.get(timeout, unit).
func (f *siliconFuture) GetWithin(timeout time.Duration) []*Failure {
	select {
	case <-f.done:
		return f.Get()
	default:
	}
	timer := time.NewTimer(timeout)
	defer timer.Stop()
	select {
	case <-f.done:
		return f.Get()
	case <-timer.C:
		panic(&siliconTimeoutException{rt.NewThrowable("java.util.concurrent.TimeoutException", "")})
	}
}

// siliconNoClassDefFoundError stands for java.lang.NoClassDefFoundError.
type siliconNoClassDefFoundError struct{ rt.Throwable }

// siliconIsException is the type test `_: Exception`: every throwable but the subclasses of java.lang.Error.
func siliconIsException(e error) bool {
	switch e.(type) {
	case *rt.AssertionError, *rt.NotImplementedError, *siliconNoClassDefFoundError:
		return false
	}
	return true
}

// Verify2: def verify(program: ast.Program, cfgs: Seq[SilverCfg]): SilVerificationResult
func (x *Silicon) Verify2(program *silver.Program, cfgs []*silver.SilverCfg) silver.VerificationResult {
    x.requireOrdinarySiliconProjection()
    if observed:=x.scopedTerminal;observed!=nil{
        if observed.nativeVerifyEntered{observed.ambiguous=true}
        observed.nativeVerifyEntered=true
    }
	switch x.lifetimeState.(type) {
	case *InstantiatedT:
		panic(rt.NewRuntimeException("Silicon hasn't been configured yet"))
	case *ConfiguredT:
		panic(rt.NewRuntimeException("Silicon hasn't been started yet"))
	case *StartedT: /* OK */
	case *RunningT:
		x.reset()
	default:
		panic(rt.NewMatchError(x.lifetimeState))
	}

	x.lifetimeState = Running

	x.Logger().Debug(fmt.Sprintf("%s started %s", x.name, time.Now().Format("2006-01-02 15:04:05 MST")))

	/* Do not save the filename if the filename corresponds to the dummy one or `--ignoreFile` has been specified.
	 * Clients assume that the filename is ignored if `--ignoreFile` is used but calling `Paths.get` on it effectively
	 * tries to parse the given string as path. For example, the following string causes an exception on Windows (and
	 * only on Windows): `_programID_d:\a\test`
	 *
	 * TODO: Figure out what happens when ViperServer is used. */
	inputFile := rt.None[string]()
	if x.Config().File().Apply() != SiliconObj.DummyInputFilename() && !x.Config().IgnoreFile().GetOrElse(func() bool { return false }) {
		inputFile = rt.Some(x.Config().File().Apply())
	}
	MultiRunRecorders.SetSource(inputFile)

	// TODO: Check consistency of cfgs.
	consistencyErrors := Consistency.Check(program)

	if len(consistencyErrors) != 0 {
		return silver.NewFailure(rt.Up[silver.AbstractError](consistencyErrors))
	}

	result := rt.None[silver.VerificationResult]()

	future := siliconSubmit(func() []*Failure { return x.runVerifier(program, cfgs, inputFile) })
    if observed:=x.scopedTerminal;observed!=nil{
        if observed.task!=nil{observed.ambiguous=true}
        observed.task=future
    }

	rt.TryCatch(func() struct{} {
		var failures []*Failure
		if x.Config().Timeout().ToOption().GetOrElse(func() int { return 0 }) == 0 {
			failures = future.Get()
		} else {
			failures = future.GetWithin(time.Duration(x.Config().Timeout().Apply()) * time.Second)
		}

		result = rt.Some(ReportingPkg.CondenseToViperResult(rt.Up[VerificationResult](failures)))
		return struct{}{}
	}, func(e error) (struct{}, bool) { /* Catch exceptions thrown during verification (errors are not caught) */
		if _, ok := e.(*siliconTimeoutException); ok {
			x.SymbExLog().Close()
			if x.Config().IdeModeAdvanced().Apply() {
				x.reporter.Report(silver.NewExecutionTraceReport(rt.Up[any](x.SymbExLog().Logs()), []any{}, []any{}))
			}
			result = rt.Some[silver.VerificationResult](silver.NewFailure([]silver.AbstractError{
				silver.NewTimeoutOccurred(int64(x.Config().Timeout().Apply()), "second(s)")}))
			return struct{}{}, true
		}
		if siliconIsException(e) && !x.Config().DisableCatchingExceptions().Apply() {
			x.Config().AssertVerified() // Raises an exception itself, if it fails

			/* An exception's root cause might be an error; the following code takes care of that */
			viperError := ReportingPkg.ExceptionToViperError(e)
			if viperError.IsLeft() {
				/* Errors are rethrown (see also the try-catch block in object SiliconRunner) */
				panic(viperError.LeftGet())
			}
			cause, failure := viperError.RightGet().F1, viperError.RightGet().F2
			x.reporter.Report(silver.NewExceptionReport(e))
			x.Logger().Debug("An exception occurred:", cause)    /* Log exception if requested */
			result = rt.Some[silver.VerificationResult](failure) /* Return exceptions as regular verification failures */
			return struct{}{}, true
		}
		return struct{}{}, false
	}, nil /* the finally block only shuts the executor down, see siliconSubmit */)

	rt.Assert(result.NonEmpty(), func() string { return "The result of the verification run wasn't stored appropriately" })
	return result.Get()
}

// runVerifier: private def runVerifier(program: ast.Program, cfgs: Seq[SilverCfg], inputFile: Option[String]): List[Failure]
func (x *Silicon) runVerifier(program *silver.Program, cfgs []*silver.SilverCfg, inputFile rt.Option[string]) []*Failure {
	//    verifier.bookkeeper.branches = 1
	/*verifier.bookkeeper.*/
	x.startTime = time.Now().UnixMilli()

	results := x.verifier.Verify(program, cfgs, inputFile)

	/*verifier.bookkeeper.*/
	x.elapsedMillis = time.Now().UnixMilli() - /*verifier.bookkeeper.*/ x.startTime

	// note that we do not extract 'previous' verification errors from VerificationResult's `previous` field
	// because this is expected to have already been done in `verifier.verify` (for each member).
	failures := rt.SortWith(
		rt.CollectType[*Failure](results), /* Ignore successes */
		func(a, b *Failure) bool {
			ka, kb := x.failureSortingCriterion(a), x.failureSortingCriterion(b)
			return ka.F1 < kb.F1 || (ka.F1 == kb.F1 && ka.F2 < kb.F2)
		})

	//    if (config.showStatistics.isDefined) {
	//      val proverStats = verifier.decider.statistics()
	//
	//      verifier.bookkeeper.proverStatistics = proverStats
	//      verifier.bookkeeper.errors = failures.length
	//
	//      config.showStatistics.get match {
	//        case None =>
	//
	//        case Some((Config.Sink.Stdio, "")) =>
	//          log.info("")
	//          log.info(verifier.bookkeeper.toString)
	//          log.info("")
	//
	//        case Some((Config.Sink.File, path)) =>
	//          viper.silver.utility.Common.toFile(verifier.bookkeeper.toJson, new File(path))
	//
	//        case _ => /* Should never be reached if the arguments to showStatistics have been validated */
	//      }
	//    }

	rt.Foreach(failures, func(f *Failure) { x.logFailure(f, func(s string) { x.Logger().Debug(s) }) })
	x.Logger().Debug(fmt.Sprintf("Verification finished in %s with %d error(s)",
		silver.FormatPkg.FormatMillisReadably( /*verifier.bookkeeper.*/ x.elapsedMillis),
		len(failures)))

	return failures
}

// failureSortingCriterion: private def failureSortingCriterion(f: Failure): (Int, Int)
func (*Silicon) failureSortingCriterion(f *Failure) rt.Tuple2[int, int] {
	// apply transformers if available:
	var transformedError silver.AbstractError = f.Message()
	if e, ok := f.Message().(interface {
		silver.AbstractVerificationError
		TransformedError() silver.AbstractError
	}); ok {
		transformedError = e.TransformedError()
	}
	/* Order failures according to source position */
	if pos, ok := transformedError.Pos().(silver.HasLineColumn); ok {
		return rt.T2(pos.Line(), pos.Column())
	}
	return rt.T2(-1, -1)
}

// logFailure: private def logFailure(failure: Failure, log: String => Unit): Unit
func (*Silicon) logFailure(failure *Failure, log func(string)) { //TODO:J log context?
	log("\n" + failure.Message().ReadableMessage2(true, true))
}

// setLogLevelsFromConfig: private def setLogLevelsFromConfig(): Unit
func (x *Silicon) setLogLevelsFromConfig() {
	// Set level of main (package) logger
	x.Config().LogLevel().ToOption().
		Map(func(s string) logging.Level { return logging.ToLevel(s, logging.LevelDebug) }).
		Foreach(func(level logging.Level) {
			SiliconRunner.Logger().SetLevel(level)

			packageLogger := logging.GetLogger("viper.silicon")
			packageLogger.SetLevel(level)
		})

	// Set levels of specialised loggers (e.g. for heuristics)
	x.Config().Logger().Foreach(func(loggerName string, loggerLevelString string) {
		logger := logging.GetLogger(loggerName)
		logger.SetLevel(logging.ToLevel(loggerLevelString, logging.LevelDebug))
	})
}

// SiliconFrontend: class SiliconFrontend(override val reporter: Reporter,
// override implicit val logger: Logger = ViperStdOutLogger("SiliconFrontend", "INFO").get) extends SilFrontend
type SiliconFrontend interface {
	silver.SilFrontend
	Is_SiliconFrontend()
	// SiliconInstance is the protected var siliconInstance.
	SiliconInstance() *Silicon
	SetSiliconInstance(v *Silicon)
}

// SiliconFrontendBase holds the state and behaviour of SiliconFrontend.
type SiliconFrontendBase struct {
    sourceDirect *sourceDirectSiliconFrontendOwner
	silver.SilFrontendBase

	siliconLogger   func() *logging.Logger
	siliconInstance *Silicon
}

// InitSiliconFrontend is the constructor of SiliconFrontend; it must be called after InitSelf. The logger is
// passed as a function, because the object SiliconRunner is initialised lazily in Scala but eagerly in Go,
// and creating its default logger attaches an appender.
func (b *SiliconFrontendBase) InitSiliconFrontend(self SiliconFrontend, reporter silver.Reporter, logger func() *logging.Logger) {
    b.requireOrdinarySiliconFrontendProjection()
	b.siliconLogger = logger
	b.InitSilFrontend(self, reporter)
}

func siliconFrontendDefaultLogger() *silver.ViperLogger {
	return silver.ViperStdOutLogger.Apply("SiliconFrontend", "INFO")
}

// SiliconFrontendImpl is the class SiliconFrontend itself.
type SiliconFrontendImpl struct{ SiliconFrontendBase }

func NewSiliconFrontend(reporter silver.Reporter, logger *logging.Logger) SiliconFrontend {
	x := &SiliconFrontendImpl{}
	x.InitSelf(x)
	x.InitSiliconFrontend(x, reporter, func() *logging.Logger { return logger })
	return x
}

func (*SiliconFrontendBase) Is_SiliconFrontend() {}

// Logger: override implicit val logger: Logger
func (b *SiliconFrontendBase) Logger() *logging.Logger { return b.siliconLogger() }

func (b *SiliconFrontendBase) SiliconInstance() *Silicon     { return b.siliconInstance }
func (b *SiliconFrontendBase) SetSiliconInstance(v *Silicon) { b.requireOrdinarySiliconFrontendProjection(); b.siliconInstance = v }

// BackendTypeFormat: override def backendTypeFormat: Option[String] = Some("SMTLIB")
func (b *SiliconFrontendBase) BackendTypeFormat() rt.Option[string] { b.requireOrdinarySiliconFrontendProjection(); return rt.Some("SMTLIB") }

// AttachDependencyAnalysisInfo: override protected def attachDependencyAnalysisInfo: Boolean
func (b *SiliconFrontendBase) AttachDependencyAnalysisInfo() bool {
    if b!=nil && b.sourceDirect!=nil {
        value,known:=sourceDirectSiliconFrontendAttachDependencyAnalysisInfo(b)
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SiliconFrontend.attachDependencyAnalysisInfo unavailable"}) }
        return value
    }
	return b.siliconInstance != nil && b.siliconInstance.Config() != nil && b.siliconInstance.Config().IsDependencyAnalysisEnabled()
}

// CreateVerifier: def createVerifier(fullCmd: String)
func (b *SiliconFrontendBase) CreateVerifier(fullCmd string) silver.Verifier {
    b.requireOrdinarySiliconFrontendProjection()
	b.siliconInstance = NewSilicon(b.Reporter(), []rt.Tuple2[string, any]{rt.T2[string, any]("args", fullCmd)})

	return b.siliconInstance
}

// ConfigureVerifier: def configureVerifier(args: Seq[String])
func (b *SiliconFrontendBase) ConfigureVerifier(args []string) silver.SilFrontendConfig {
    b.requireOrdinarySiliconFrontendProjection()
	b.siliconInstance.ParseCommandLine(args)

	if b.siliconInstance.Config().Error().IsEmpty() && !b.siliconInstance.Config().Exit() {
		/** Parsing the provided command-line options might fail, in which the resulting error
		 * is recorded in `siliconInstance.config.error`
		 * (see also [[viper.silver.frontend.SilFrontendConfig.onError]]).
		 */
		b.siliconInstance.Start()
	}

	return b.siliconInstance.Config()
}

// Init: override def init(verifier: SilVerifier): Unit
func (b *SiliconFrontendBase) Init(verifier silver.Verifier) {
    b.requireOrdinarySiliconFrontendProjection()
	switch silicon := verifier.(type) {
	case *Silicon:
		b.siliconInstance = silicon
	default:
		panic(rt.NewRuntimeException("Expected verifier to be an instance of Silicon but got an instance " +
			fmt.Sprintf("of class %s", rt.ScalaClassName(verifier))))
	}

	b.SilFrontendBase.Init(verifier)

	if config := b.siliconInstance.Config(); config != nil {
		b.SetConfig_(config)
	} else {
		b.SetConfig_(nil)
	}
}

// SiliconFrontendAPI: class SiliconFrontendAPI(override val reporter: Reporter)
// extends SiliconFrontend(reporter) with ViperFrontendAPI
//
// Silicon "frontend" for use by actual Viper frontends.
// Performs consistency check and verification.
// See [[viper.silver.frontend.ViperFrontendAPI]] for usage information.
type SiliconFrontendAPI struct {
	SiliconFrontendBase
	silver.ViperFrontendAPIMixin
    scopedTerminal *scopedNativeSiliconTerminal

	// Original ViperFrontendAPI override val phases: capture once after the base constructor.
	apiPhases []*silver.Phase
}

func NewSiliconFrontendAPI(reporter silver.Reporter) *SiliconFrontendAPI {
	x := &SiliconFrontendAPI{}
	x.InitSelf(x)
	logger := siliconFrontendDefaultLogger().Get()
	x.InitSiliconFrontend(x, reporter, func() *logging.Logger { return logger })
	x.apiPhases = silver.ViperFrontendAPI_Phases(x)
	return x
}

func (x *SiliconFrontendAPI) Phases() []*silver.Phase {
	return append([]*silver.Phase(nil), x.apiPhases...)
}
func (x *SiliconFrontendAPI) Initialize(args []string) {
    x.requireOrdinarySiliconFrontendProjection()
    if observed:=x.scopedTerminal;observed!=nil{
        if observed.initializeEntered{observed.ambiguous=true}
        observed.initializeEntered=true
    }
    silver.ViperFrontendAPI_Initialize(x,args)
    if x.scopedTerminal!=nil{x.attachScopedTerminalAfterInitialize()}
}
func (x *SiliconFrontendAPI) SetStartingState() { x.requireOrdinarySiliconFrontendProjection(); silver.ViperFrontendAPI_SetStartingState(x) }
func (x *SiliconFrontendAPI) Verify(p *silver.Program) silver.VerificationResult {
    x.requireOrdinarySiliconFrontendProjection()
    if observed:=x.scopedTerminal;observed!=nil{
        if observed.verifyEntered{observed.ambiguous=true}
        observed.verifyEntered=true
    }
    result:=silver.ViperFrontendAPI_Verify(x,p)
    if x.scopedTerminal!=nil{x.scopedTerminal.verifyReturned=true}
    return result
}
func (x *SiliconFrontendAPI) Stop() {
    x.requireOrdinarySiliconFrontendProjection()
    if observed:=x.scopedTerminal;observed!=nil{
        if observed.stopEntered{observed.ambiguous=true}
        observed.stopEntered=true
    }
    silver.ViperFrontendAPI_Stop(x)
    if x.scopedTerminal!=nil{x.scopedTerminal.stopReturned=true}
}

// MinimalSiliconFrontendAPI: class MinimalSiliconFrontendAPI(override val reporter: Reporter)
// extends SiliconFrontend(reporter) with MinimalViperFrontendAPI
//
// Silicon "frontend" for use by actual Viper frontends.
// Performs only verification (no consistency check).
// See [[viper.silver.frontend.ViperFrontendAPI]] for usage information.
type MinimalSiliconFrontendAPI struct {
	SiliconFrontendBase
	silver.ViperFrontendAPIMixin
}

func NewMinimalSiliconFrontendAPI(reporter silver.Reporter) *MinimalSiliconFrontendAPI {
	x := &MinimalSiliconFrontendAPI{}
	x.InitSelf(x)
	logger := siliconFrontendDefaultLogger().Get()
	x.InitSiliconFrontend(x, reporter, func() *logging.Logger { return logger })
	return x
}

func (*MinimalSiliconFrontendAPI) Is_MinimalViperFrontendAPI() {}
func (x *MinimalSiliconFrontendAPI) Phases() []*silver.Phase {
	return silver.MinimalViperFrontendAPI_Phases(x)
}
func (x *MinimalSiliconFrontendAPI) Initialize(args []string) {
	silver.ViperFrontendAPI_Initialize(x, args)
}
func (x *MinimalSiliconFrontendAPI) SetStartingState() {
	silver.MinimalViperFrontendAPI_SetStartingState(x)
}
func (x *MinimalSiliconFrontendAPI) Verify(p *silver.Program) silver.VerificationResult {
	return silver.ViperFrontendAPI_Verify(x, p)
}
func (x *MinimalSiliconFrontendAPI) Stop() { silver.ViperFrontendAPI_Stop(x) }

// SiliconRunnerT: object SiliconRunner extends SiliconRunnerInstance
type SiliconRunnerT struct{ SiliconRunnerInstanceBase }

var SiliconRunner = newSiliconRunner()

func newSiliconRunner() *SiliconRunnerT {
	x := &SiliconRunnerT{}
	x.InitSelf(x)
	x.InitSiliconRunnerInstance(x, siliconFrontendDefaultLogger().Get)
	return x
}

// Main: def main(args: Array[String]): Unit
func (x *SiliconRunnerT) Main(args []string) {
	x.RunMain(args)
}

// SiliconRunnerInstance: class SiliconRunnerInstance extends SiliconFrontend(StdIOReporter())
type SiliconRunnerInstance interface {
	SiliconFrontend
	Is_SiliconRunnerInstance()
	RunMain(args []string)
}

// SiliconRunnerInstanceBase holds the behaviour of SiliconRunnerInstance.
type SiliconRunnerInstanceBase struct{ SiliconFrontendBase }

// InitSiliconRunnerInstance is the constructor of SiliconRunnerInstance; it must be called after InitSelf.
func (b *SiliconRunnerInstanceBase) InitSiliconRunnerInstance(self SiliconRunnerInstance, logger func() *logging.Logger) {
	b.InitSiliconFrontend(self, silver.NewStdIOReporter("stdout_reporter", true), logger)
}

// SiliconRunnerInstanceImpl is the class SiliconRunnerInstance itself.
type SiliconRunnerInstanceImpl struct{ SiliconRunnerInstanceBase }

func NewSiliconRunnerInstance() SiliconRunnerInstance {
	x := &SiliconRunnerInstanceImpl{}
	x.InitSelf(x)
	logger := siliconFrontendDefaultLogger().Get()
	x.InitSiliconRunnerInstance(x, func() *logging.Logger { return logger })
	return x
}

func (*SiliconRunnerInstanceBase) Is_SiliconRunnerInstance() {}

// RunMain: def runMain(args: Array[String]): Unit
func (b *SiliconRunnerInstanceBase) RunMain(args []string) {
	self := b.Self().(SiliconRunnerInstance)
	exitCode := 1 /* Only 0 indicates no error - we're pessimistic here */

	submitter := silver.NewFileProgramSubmitter(self)
	submitter.SetArgs(args)

	rt.TryCatch(func() struct{} {
		self.Execute(args, rt.None[silver.FileLoader]())
		/* Will call SiliconFrontend.createVerifier and SiliconFrontend.configureVerifier */

		if self.State().Id() >= silver.DefaultStates.Verification().Id() && rt.Equal(self.Result(), silver.Success) {
			exitCode = 0
		}
		return struct{}{}
	}, func(e error) (struct{}, bool) { /* Catch exceptions and errors thrown at any point of the execution of Silicon */
		if siliconIsException(e) && (self.Config() == nil || !self.Config().(*Config).DisableCatchingExceptions().Apply()) {
			if self.Config() != nil {
				self.Config().(*Config).AssertVerified() // Raises an exception itself, if it fails
			}

			/* An exception's root cause might be an error; the following code takes care of that */
			viperError := ReportingPkg.ExceptionToViperError(e)
			if viperError.IsRight() {
				cause := viperError.RightGet().F1
				/* Report exceptions in a user-friendly way */
				self.Reporter().Report(silver.NewExceptionReport(e))
				self.Logger().Debug("An exception occurred:", cause) /* Log stack trace */
				return struct{}{}, true
			}
			/* Errors are rethrown (see below); for particular ones, additional messages are logged */
			err := viperError.LeftGet()
			if _, ok := err.(*siliconNoClassDefFoundError); ok {
				self.Reporter().Report(silver.NewInternalWarningMessage(ReportingPkg.NoClassDefFoundErrorMessage()))
				self.Reporter().Report(silver.NewExceptionReport(err))
				self.Logger().Error(ReportingPkg.NoClassDefFoundErrorMessage(), err)
			} /* else: Don't do anything special */

			panic(err)
		}
		if err, ok := e.(*siliconNoClassDefFoundError); ok {
			/* Log NoClassDefFoundErrors with an additional message */
			self.Reporter().Report(silver.NewInternalWarningMessage(ReportingPkg.NoClassDefFoundErrorMessage()))
			self.Reporter().Report(silver.NewExceptionReport(err))
			self.Logger().Error(ReportingPkg.NoClassDefFoundErrorMessage(), err)
			return struct{}{}, true
		}
		return struct{}{}, false
	}, func() {
		self.SiliconInstance().Stop()
		/* TODO: This currently seems necessary to make sure that Z3 is terminated
		 *       if Silicon is supposed to terminate prematurely because of a
		 *       timeout (--timeout). I tried a few other things, e.g. verifier.stop()
		 *       at the point where the TimeoutException is caught, but that doesn't
		 *       seem to work. A few forum posts mentioned that Process.destroy
		 *       (ultimately used by Z3ProverStdIO) only works (i.e. terminates) if
		 *       the process to kill has no input/output data left in the
		 *       corresponding streams.
		 */
	})

	rt.Exit(exitCode)
}
