// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/frontend/SilFrontend.scala

package silver

import (
	"fmt"
	"regexp"
	"time"

	"gobra-direct/viper/rt"
 "gobra-direct/viper/deps/sourcewriterlist"
)

// MissingDependencyException is case class MissingDependencyException(msg: String) extends Exception.
type MissingDependencyException struct {
	rt.Throwable
	msg string
}

func NewMissingDependencyException(msg string) *MissingDependencyException {
	return &MissingDependencyException{Throwable: rt.NewThrowable("viper.silver.frontend.MissingDependencyException", ""), msg: msg}
}

func (x *MissingDependencyException) Msg() string            { return x.msg }
func (x *MissingDependencyException) String() string         { return x.Error() }
func (*MissingDependencyException) ProductPrefix() string    { return "MissingDependencyException" }
func (x *MissingDependencyException) ProductElements() []any { return []any{x.msg} }

// FrontendStateCacheT is the object FrontendStateCache.
type FrontendStateCacheT struct {
	resolver   *Resolver
	pprogram   *PProgram
	translator *Translator
}

// FrontendStateCache holds the cached frontend state.
var FrontendStateCache = &FrontendStateCacheT{}

func (x *FrontendStateCacheT) Resolver() *Resolver     { return x.resolver }
func (x *FrontendStateCacheT) SetResolver(r *Resolver) { x.resolver = r }
func (x *FrontendStateCacheT) Pprogram() *PProgram     { return x.pprogram }
func (x *FrontendStateCacheT) SetPprogram(p *PProgram) { x.pprogram = p }
func (x *FrontendStateCacheT) Translator() *Translator { return x.translator }
func (x *FrontendStateCacheT) SetTranslator(t *Translator) {
	x.translator = t
}

// ApplicationExitReasonT is the object ApplicationExitReason extends Enumeration embedded in SilFrontend.
type ApplicationExitReasonT struct {
	rt.Enumeration
	unknownExitReason           *rt.EnumValue
	nothingToBeDone             *rt.EnumValue
	verificationSucceeded       *rt.EnumValue
	verificationFailed          *rt.EnumValue
	commandLineArgsParseFailed  *rt.EnumValue
	issueWithPlugins            *rt.EnumValue
	systemDependencyUnsatisfied *rt.EnumValue
}

// ApplicationExitReason is the enumeration of coarse-grained application exit reasons.
var ApplicationExitReason = newApplicationExitReasonT()

func newApplicationExitReasonT() *ApplicationExitReasonT {
	x := &ApplicationExitReasonT{}
	x.unknownExitReason = x.NewValueId(-2, "UNKNOWN_EXIT_REASON")
	x.nothingToBeDone = x.NewValueId(-1, "NOTHING_TO_BE_DONE")
	x.verificationSucceeded = x.NewValueId(0, "VERIFICATION_SUCCEEDED")
	x.verificationFailed = x.NewValueId(1, "VERIFICATION_FAILED")
	x.commandLineArgsParseFailed = x.NewValueId(2, "COMMAND_LINE_ARGS_PARSE_FAILED")
	x.issueWithPlugins = x.NewValueId(3, "ISSUE_WITH_PLUGINS")
	x.systemDependencyUnsatisfied = x.NewValueId(4, "SYSTEM_DEPENDENCY_UNSATISFIED")
	return x
}

// UNKNOWN_EXIT_REASON is the val UNKNOWN_EXIT_REASON = Value(-2).
func (x *ApplicationExitReasonT) UNKNOWN_EXIT_REASON() *rt.EnumValue { return x.unknownExitReason }

// NOTHING_TO_BE_DONE is the val NOTHING_TO_BE_DONE = Value(-1).
func (x *ApplicationExitReasonT) NOTHING_TO_BE_DONE() *rt.EnumValue { return x.nothingToBeDone }

// VERIFICATION_SUCCEEDED is the val VERIFICATION_SUCCEEDED = Value(0).
func (x *ApplicationExitReasonT) VERIFICATION_SUCCEEDED() *rt.EnumValue {
	return x.verificationSucceeded
}

// VERIFICATION_FAILED is the val VERIFICATION_FAILED = Value(1).
func (x *ApplicationExitReasonT) VERIFICATION_FAILED() *rt.EnumValue { return x.verificationFailed }

// COMMAND_LINE_ARGS_PARSE_FAILED is the val COMMAND_LINE_ARGS_PARSE_FAILED = Value(2).
func (x *ApplicationExitReasonT) COMMAND_LINE_ARGS_PARSE_FAILED() *rt.EnumValue {
	return x.commandLineArgsParseFailed
}

// ISSUE_WITH_PLUGINS is the val ISSUE_WITH_PLUGINS = Value(3).
func (x *ApplicationExitReasonT) ISSUE_WITH_PLUGINS() *rt.EnumValue { return x.issueWithPlugins }

// SYSTEM_DEPENDENCY_UNSATISFIED is the val SYSTEM_DEPENDENCY_UNSATISFIED = Value(4).
func (x *ApplicationExitReasonT) SYSTEM_DEPENDENCY_UNSATISFIED() *rt.EnumValue {
	return x.systemDependencyUnsatisfied
}

func (x *ApplicationExitReasonT) UnknownExitReason() *rt.EnumValue { return x.unknownExitReason }
func (x *ApplicationExitReasonT) NothingToBeDone() *rt.EnumValue   { return x.nothingToBeDone }
func (x *ApplicationExitReasonT) VerificationSucceeded() *rt.EnumValue {
	return x.verificationSucceeded
}
func (x *ApplicationExitReasonT) VerificationFailed() *rt.EnumValue { return x.verificationFailed }
func (x *ApplicationExitReasonT) CommandLineArgsParseFailed() *rt.EnumValue {
	return x.commandLineArgsParseFailed
}
func (x *ApplicationExitReasonT) IssueWithPlugins() *rt.EnumValue { return x.issueWithPlugins }
func (x *ApplicationExitReasonT) SystemDependencyUnsatisfied() *rt.EnumValue {
	return x.systemDependencyUnsatisfied
}

// SilFrontend is the trait with common functionality to implement a command-line verifier for Viper.
type SilFrontend interface {
	DefaultFrontend
	Is_SilFrontend()
	// AppExitReason_ is the protected var _appExitReason.
	AppExitReason_() *rt.EnumValue
	// AppExitCode is def appExitCode: Int = _appExitReason.id.
	AppExitCode() int
	// SpecifyAppExitCode is the protected def specifyAppExitCode(): Unit.
	SpecifyAppExitCode()
	// ResetPlugins is def resetPlugins(): Unit.
	ResetPlugins()
	// CreateVerifier is def createVerifier(fullCmd: String): Verifier.
	CreateVerifier(fullCmd string) Verifier
	// ConfigureVerifier is def configureVerifier(args: Seq[String]): SilFrontendConfig.
	ConfigureVerifier(args []string) SilFrontendConfig
	// Verifier is def verifier: Verifier = _ver.
	Verifier() Verifier
	// Ver_ is the protected var _ver.
	Ver_() Verifier
	// Config_ is the protected var _config.
	Config_() SilFrontendConfig
	// Config is def config: SilFrontendConfig = _config.
	Config() SilFrontendConfig
	// DefaultPluginCount is def defaultPluginCount: Int = defaultPlugins.size.
	DefaultPluginCount() int
	// BackendTypeFormat is def backendTypeFormat: Option[String] = None.
	BackendTypeFormat() rt.Option[string]
	// Fp is the protected val fp.
	Fp() *FastParser
	// Plugins_ is the private var _plugins.
	Plugins_() *SilverPluginManager
	SetPlugins_(pm *SilverPluginManager)
	// Plugins is def plugins: SilverPluginManager = _plugins.
	Plugins() *SilverPluginManager
	// StartTime_ is the protected var _startTime.
	StartTime_() int64
	// StartTime is def startTime: Time = _startTime.
	StartTime() Time
	// GetTime is def getTime: Long = System.currentTimeMillis() - _startTime.
	GetTime() int64
	// ResetMessages is def resetMessages(): Unit.
	// SetVerifier is def setVerifier(verifier: Verifier): Unit.
	SetVerifier(verifier Verifier)
	// Prepare is def prepare(args: Seq[String]): Boolean.
	Prepare(args []string) bool
	// Execute is def execute(args: Seq[String], loader: Option[FileLoader] = None): Unit.
	Execute(args []string, loader rt.Option[FileLoader])
	// Reset3 is override def reset(input: Path): Unit.
	// SetStartTime is def setStartTime(): Unit.
	SetStartTime()
	// GetVerifierName is def getVerifierName: String.
	GetVerifierName() string
	// Verification is override def verification().
	// Finish is def finish(): Unit.
	Finish()
	// ParseCommandLine is the protected def parseCommandLine(args: Seq[String]): Unit.
	ParseCommandLine(args []string)
	// ParsingInner is def parsingInner(input: String, expandMacros: Boolean): DefaultFrontend_Result.
	ParsingInner(input string, expandMacros bool) DefaultFrontend_Result
	// DoParsing is override def doParsing(input: String).
	// DoSemanticAnalysis is override def doSemanticAnalysis(input: PProgram).
	// AttachDependencyAnalysisInfo is the protected def attachDependencyAnalysisInfo: Boolean = false.
	AttachDependencyAnalysisInfo() bool
	// DoTranslation is override def doTranslation(input: PProgram).
	// DoConsistencyCheck is def doConsistencyCheck(input: Program).
}

// SilFrontendBase holds the state and behaviour of the trait SilFrontend.
type SilFrontendBase struct {
	DefaultFrontendBase

	appExitReason        *rt.EnumValue
	ver_                 Verifier
	config_              SilFrontendConfig
    sourceCLIConfig *sourceSilFrontendConfig
	plugins_             *SilverPluginManager
	initialPlugins       rt.Lazy[*SilverPluginManager]
	startTime_           int64
	fp_                  *FastParser
	refutePlugin         string
	smokeDetectionPlugin string
	defaultPlugins       []string
 sourceDefaultPlugins sourcewriterlist.List[string]
}

// InitSilFrontend initialises the sil frontend bases; it must be called after InitSelf.
func (b *SilFrontendBase) InitSilFrontend(self SilFrontend, reporter Reporter) {b.initSilFrontend(self,reporter,false)}
func (b *SilFrontendBase) initSilFrontend(self SilFrontend,reporter Reporter,sourceMode bool,witness ...*sourcePluginReflection){
	if reporter != nil {
		b.reporter = reporter
	}
	b.initDefaultFrontend(self,nil,sourceMode)
	b.appExitReason = ApplicationExitReason.UNKNOWN_EXIT_REASON()
	b.refutePlugin = "viper.silver.plugin.standard.refute.RefutePlugin"
	b.smokeDetectionPlugin = "viper.silver.plugin.standard.smoke.SmokeDetectionPlugin"
 if sourceMode{
  b.sourceDefaultPlugins=sourceSilFrontendDefaultPluginNames(b.refutePlugin)
  b.defaultPlugins=b.sourceDefaultPlugins.Values()
  b.fp_=NewScopedSourceFastParser()
  var w *sourcePluginReflection
  if len(witness)==1{w=witness[0]}
  if !sourceInitSilFrontendPlugins(b,self,w){panic(SourceAnnotationInfoUnavailable{Stage:"actual source initial nonempty plugin manager witness"})}
 }else{
	b.defaultPlugins = []string{
		"viper.silver.plugin.standard.adt.AdtPlugin",
		"viper.silver.plugin.standard.termination.TerminationPlugin",
		"viper.silver.plugin.standard.predicateinstance.PredicateInstancePlugin",
		b.refutePlugin,
	}
  b.fp_=NewFastParser()
 }
}

func joinWithColon(xs []string) string {
	out := ""
	for i, s := range xs {
		if i > 0 {
			out += ":"
		}
		out += s
	}
	return out
}

func (*SilFrontendBase) Is_SilFrontend() {}

// AppExitReason_ is the protected var _appExitReason.
func (b *SilFrontendBase) AppExitReason_() *rt.EnumValue { return b.appExitReason }

// AppExitCode is def appExitCode: Int = _appExitReason.id.
func (b *SilFrontendBase) AppExitCode() int { return b.appExitReason.Id() }

// SpecifyAppExitCode is the protected def specifyAppExitCode(): Unit.
func (b *SilFrontendBase) SpecifyAppExitCode() {
	self := b.Self().(SilFrontend)
	if self.State().Id() >= DefaultStates.Verification().Id() {
		switch self.Result().(type) {
		case *SuccessT:
			b.appExitReason = ApplicationExitReason.VERIFICATION_SUCCEEDED()
		case *Failure:
			b.appExitReason = ApplicationExitReason.VERIFICATION_FAILED()
		}
	}
}

// ResetPlugins is def resetPlugins(): Unit.
func (b *SilFrontendBase) ResetPlugins() {
	self := b.Self().(SilFrontend)
	var pluginsArg rt.Option[string]
	if cfg := b.config_; cfg != nil {
		// concat defined plugins and default plugins
		// we do not use sets here as the order of plugins matters!
		// note that the smoke detection plugin requires the refute plugin
		var smokeDetectionAndDependencies []string
		if cfg.EnableSmokeDetection().Apply() {
			smokeDetectionAndDependencies = []string{b.smokeDetectionPlugin, b.refutePlugin}
		}
		var pluginClasses []string
		pluginClasses = append(pluginClasses, smokeDetectionAndDependencies...)
		if !cfg.DisableDefaultPlugins().Apply() {
			for _, p := range b.defaultPlugins {
				if !containsString(smokeDetectionAndDependencies, p) {
					pluginClasses = append(pluginClasses, p)
				}
			}
		}
		if pl, ok := cfg.Plugin().ToOption().Unpack(); ok {
			pluginClasses = append(pluginClasses, rt.JavaSplit(pl, ":")...)
		}

		seen := map[string]int{}
		for _, c := range pluginClasses {
			seen[c]++
		}
		var duplicates []string
		for _, c := range pluginClasses {
			if seen[c] > 1 && !containsString(duplicates, c) {
				duplicates = append(duplicates, c)
			}
		}
		if len(duplicates) > 0 {
			b.Self().(Frontend).Reporter().Report(NewConfigurationWarning(
				"The following plugins will be executed multiple times, which is most likely a configuration mistake: " +
					rt.MkString(duplicates, "", ", ", "") + "."))
		}

		if len(pluginClasses) == 0 {
			pluginsArg = rt.None[string]()
		} else {
			pluginsArg = rt.Some(joinWithColon(pluginClasses))
		}
	} else {
		pluginsArg = rt.None[string]()
	}
	b.plugins_ = SilverPluginManagerObj.Apply(pluginsArg, self.Reporter(), self.Logger(), b.config_, b.fp_)
	if par, ok := self.Reporter().(PluginAwareReporter); ok {
		par.SetPluginManager(rt.Some(b.plugins_))
	}
}

func containsString(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

// Verifier is def verifier: Verifier = _ver.
func (b *SilFrontendBase) Verifier() Verifier { return b.ver_ }

// Ver_ is the protected var _ver: Verifier.
func (b *SilFrontendBase) Ver_() Verifier { return b.ver_ }

// Config_ is the protected var _config: SilFrontendConfig.
func (b *SilFrontendBase) Config_() SilFrontendConfig { return b.config_ }

// SetConfig_ sets the protected var _config.
func (b *SilFrontendBase) SetConfig_(v SilFrontendConfig) { b.config_ = v }

// Config is def config: SilFrontendConfig = _config.
func (b *SilFrontendBase) Config() SilFrontendConfig { return b.config_ }

// DefaultPluginCount is def defaultPluginCount: Int = defaultPlugins.size.
func (b *SilFrontendBase) DefaultPluginCount() int { if b.fp_!=nil&&b.fp_.sourceParserMode{if !sourceFrontendPluginNamesKnown(b){panic(SourceAnnotationInfoUnavailable{Stage:"actual source default plugins"})};return b.sourceDefaultPlugins.Len()};return len(b.defaultPlugins) }

// BackendTypeFormat is def backendTypeFormat: Option[String] = None.
func (*SilFrontendBase) BackendTypeFormat() rt.Option[string] { return rt.None[string]() }

// Fp is the protected val fp = new FastParser().
func (b *SilFrontendBase) Fp() *FastParser { return b.fp_ }

// Plugins_ is the private var _plugins.
//
//	private var _plugins: SilverPluginManager = SilverPluginManager(defaultPlugins match { ... })(reporter, logger, _config, fp)
//
// The initial value is computed on first use: a subclass may override Logger() with a default logger that must
// not be created before it is needed. _config is still null when the Scala trait is initialised.
func (b *SilFrontendBase) Plugins_() *SilverPluginManager {
 if b.fp_!=nil&&b.fp_.sourceParserMode{p,known:=sourceInitialFrontendPlugins(b);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source nonempty plugins getter"})};return p}
	if b.plugins_ != nil {
		return b.plugins_
	}
	return b.initialPlugins.Get(func() *SilverPluginManager {
		arg := rt.None[string]()
		if len(b.defaultPlugins) != 0 {
			arg = rt.Some(joinWithColon(b.defaultPlugins))
		}
		self := b.Self().(SilFrontend)
		return SilverPluginManagerObj.Apply(arg, self.Reporter(), self.Logger(), nil, b.fp_)
	})
}

// SetPlugins_ sets the private var _plugins.
func (b *SilFrontendBase) SetPlugins_(pm *SilverPluginManager) { if b.fp_!=nil&&b.fp_.sourceParserMode{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source plugin manager reset"})};b.plugins_ = pm }

// Plugins is def plugins: SilverPluginManager = _plugins.
func (b *SilFrontendBase) Plugins() *SilverPluginManager { return b.Plugins_() }

// StartTime_ is the protected var _startTime: Long.
func (b *SilFrontendBase) StartTime_() int64 { return b.startTime_ }

// StartTime is def startTime: Time = _startTime.
func (b *SilFrontendBase) StartTime() Time { return Time(b.startTime_) }

// GetTime is def getTime: Long = System.currentTimeMillis() - _startTime.
func (b *SilFrontendBase) GetTime() int64 { return time.Now().UnixMilli() - b.startTime_ }

// ResetMessages is def resetMessages(): Unit = Consistency.resetMessages().
func (*SilFrontendBase) ResetMessages() {
	Consistency.ResetMessages()
}

// SetVerifier is def setVerifier(verifier: Verifier): Unit.
func (b *SilFrontendBase) SetVerifier(verifier Verifier) { b.ver_ = verifier }

// Prepare is def prepare(args: Seq[String]): Boolean.
func (b *SilFrontendBase) Prepare(args []string) bool {
	self := b.Self().(SilFrontend)
	self.Reporter().Report(NewCopyrightReport(b.ver_.Signature())) //${_ver.copyright}") // we agreed on 11/03/19 to drop the copyright

	/* Parse command line arguments and populate _config */
	self.ParseCommandLine(args)

	/* Handle errors occurred while parsing of command-line options */
	if errMsg, ok := b.config_.Error().Unpack(); ok {
		/* The command line arguments could not be parses. Hence, we should not
		 * ready any arguments-related value from _config!
		 */
		self.Reporter().Report(NewInvalidArgumentsReport(b.ver_.Signature(), []AbstractError{NewCliOptionError(errMsg + ".")}))
		b.appExitReason = ApplicationExitReason.COMMAND_LINE_ARGS_PARSE_FAILED()
		return false
	} else if b.config_.Exit() {
		/* Parsing succeeded, but the frontend should exit immediately never the less. */
		b.appExitReason = ApplicationExitReason.NOTHING_TO_BE_DONE()
		return false
	}

	// print dependencies if necessary
	if b.config_.Dependencies().Apply() {
		self.Reporter().Report(NewExternalDependenciesReport(b.ver_.Dependencies()))
	}
	return true
}

// Execute is def execute(args: Seq[String], loader: Option[FileLoader] = None): Unit.
func (b *SilFrontendBase) Execute(args []string, loader rt.Option[FileLoader]) {
	self := b.Self().(SilFrontend)
	self.SetStartTime()

	/* Create the verifier */
	b.ver_ = self.CreateVerifier(joinWithSpace(args))

	if l, ok := loader.Unpack(); ok {
		b.loader_ = l
	}
	if !self.Prepare(args) {
		return
	}

	// initialize the translator
	self.Init(self.Ver_())

	// set the file we want to verify
	pluginErr := func() (pluginErr PluginException) {
		defer func() {
			if r := recover(); r != nil {
				if pe, ok := r.(PluginException); ok {
					pluginErr = pe
				} else {
					panic(r)
				}
			}
		}()
		self.Reset3(rt.NewPath(b.config_.File().Apply()))
		return nil
	}()
	if pluginErr != nil {
		self.Reporter().Report(NewExceptionReport(pluginErr))
		b.appExitReason = ApplicationExitReason.ISSUE_WITH_PLUGINS()
		return
	}

	// Parse, type check, translate and verify
	func() {
		defer func() {
			if r := recover(); r != nil {
				if md, ok := r.(*MissingDependencyException); ok {
					fmt.Println("Missing dependency exception: " + md.Msg())
					self.Reporter().Report(NewMissingDependencyReport(md.Msg()))
				} else {
					panic(r)
				}
			}
		}()
		self.RunAllPhases()
		self.Finish()
	}()
}

func joinWithSpace(xs []string) string {
	out := ""
	for i, s := range xs {
		if i > 0 {
			out += " "
		}
		out += s
	}
	return out
}

// Reset3 is override def reset(input: Path): Unit.
func (b *SilFrontendBase) Reset3(input *rt.Path) {
	self := b.Self().(SilFrontend)
	b.DefaultFrontendBase.Reset3(input)

	if b.config_ != nil {
		self.ResetPlugins()
		if cf, ok := self.Reporter().(ConfigurableReporter); ok {
			cf.SetConfig(rt.Some(b.config_))
		}
	}
}

// SetStartTime is def setStartTime(): Unit.
func (b *SilFrontendBase) SetStartTime() {
	b.startTime_ = time.Now().UnixMilli()
}

var silFrontendSiliconPattern = regexp.MustCompile(`(?i)(silicon)`)
var silFrontendCarbonPattern = regexp.MustCompile(`(?i)(carbon)`)

// GetVerifierName is def getVerifierName: String.
// TODO: do not hard code names of implementations into SilFrontend.
func (b *SilFrontendBase) GetVerifierName() string {
	self := b.Self().(SilFrontend)
	if silFrontendSiliconPattern.MatchString(self.Verifier().Name()) {
		return "silicon"
	}
	if silFrontendCarbonPattern.MatchString(self.Verifier().Name()) {
		return "carbon"
	}
	return self.Verifier().Name()
}

// Verification is override def verification(): Unit.
func (b *SilFrontendBase) Verification2() {
 if b.sourceState!=nil{if !b.sourceSilVerification2(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source SilFrontend verification"})};return}
	self := b.Self().(SilFrontend)
	filter := func(input *Program) DefaultFrontend_Result {
		res := self.Plugins().BeforeMethodFilter(input)
		if inputPlugin, ok := res.Unpack(); ok {
			var program *Program
			if names, ok := self.Config().Select().ToOption().Unpack(); ok {
				namesSet := map[string]bool{}
				for _, n := range rt.JavaSplit(names, ",") {
					namesSet[n] = true
				}
				chopped := PluginAwareChopper.Chop(inputPlugin, rt.Some(func(m Member) bool {
					return namesSet[m.Name()]
				}), rt.Some(1), Default)
				if len(chopped) == 0 {
					self.Reporter().Report(NewWarningsDuringTypechecking([]*TypecheckerWarning{
						NewTypecheckerWarning("No members were selected.", inputPlugin.Pos()),
					}))
					program = NewProgram(nil, nil, nil, nil, nil, nil, inputPlugin.Pos(), inputPlugin.Info(), inputPlugin.ErrT())
				} else {
					program = chopped[0]
				}
			} else {
				program = inputPlugin
			}

			if programPlugin, ok := self.Plugins().BeforeVerify(program).Unpack(); ok {
				return NewSucc(programPlugin)
			}
			return NewFail(self.Plugins().Errors())
		}
		return NewFail(self.Plugins().Errors())
	}

	if rt.Equal(self.State(), DefaultStates.ConsistencyCheck()) && len(self.Errors_()) == 0 {
		switch r := filter(self.Program_().Get()).(type) {
		case *Succ:
			b.SetProgram_(rt.As[*Program](r.A()))
		case *Fail:
			b.AppendErrors_(r.Errors())
		}
	}
	b.DefaultFrontendBase.Verification2()
	if vr, ok := b.verificationResult_.Unpack(); ok {
		b.verificationResult_ = rt.Some(self.Plugins().MapVerificationResult(self.Program_().Get(), vr))
	}
}

// SetProgram_ sets the protected var _program.
func (b *DefaultFrontendBase) SetProgram_(p *Program) { b.program_ = rt.Some(p) }

// AppendErrors_ appends to the protected var _errors.
func (b *DefaultFrontendBase) AppendErrors_(es []AbstractError) {
	b.errors_ = rt.Append(b.errors_, es...)
}

// Finish is def finish(): Unit.
func (b *SilFrontendBase) Finish() {
 if b.sourceState!=nil{if !b.sourceFinish(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source SilFrontend finish"})};return}
	self := b.Self().(SilFrontend)
	tRes := self.Result().TransformedResult()
	res := self.Plugins().BeforeFinish(tRes)
	var filteredRes VerificationResult
	switch r := res.(type) {
	case *SuccessT:
		filteredRes = res
	case *Failure:
		// Remove duplicate errors
		filteredRes = NewFailure(distinctByErrors(r.Errors(), SilFrontend_failureFilterAndGroupingCriterion))
	default:
		panic(rt.NewMatchError(res))
	}
	b.verificationResult_ = rt.Some(filteredRes)
	switch f := filteredRes.(type) {
	case *SuccessT:
		self.Reporter().Report(NewOverallSuccessMessage(self.Verifier().Name(), Time(self.GetTime())))
	case *Failure:
		self.Reporter().Report(NewOverallFailureMessage(self.Verifier().Name(), Time(self.GetTime()), f))
	}
}

// SilFrontend_failureFilterAndGroupingCriterion is the private def failureFilterAndGroupingCriterion(e: AbstractError): String.
func SilFrontend_failureFilterAndGroupingCriterion(e AbstractError) string {
	// apply transformers if available:
	var transformedError AbstractError = e
	if ave, ok := e.(AbstractVerificationError); ok {
		transformedError = ave.TransformedError()
	}
	// create a string that identifies the given failure:
	return transformedError.ReadableMessage()
}

// distinctByErrors is the Scala errors.distinctBy(criterion).
func distinctByErrors(xs []AbstractError, criterion func(AbstractError) string) []AbstractError {
	out := []AbstractError{}
	seen := map[string]bool{}
	for _, x := range xs {
		k := criterion(x)
		if !seen[k] {
			seen[k] = true
			out = append(out, x)
		}
	}
	return out
}

// ParseCommandLine is the protected def parseCommandLine(args: Seq[String]): Unit.
func (b *SilFrontendBase) ParseCommandLine(args []string) {
	self := b.Self().(SilFrontend)
	b.config_ = self.ConfigureVerifier(args)
}

// ParsingInner is def parsingInner(input: String, expandMacros: Boolean): Result[PProgram].
func (b *SilFrontendBase) ParsingInner(input string, expandMacros bool) DefaultFrontend_Result {
    if b.fp_!=nil&&b.fp_.sourceParserMode{return b.sourceParsingInner(input,expandMacros)}
	self := b.Self().(SilFrontend)
	file := b.inputFile_.Get()
	res := self.Plugins().BeforeParse(input, false)
	if inputPlugin, ok := res.Unpack(); ok {
		result := b.fp_.Parse(inputPlugin, file, rt.Some(self.Plugins()), b.loader_, expandMacros)
		allWarnings := true
		for _, p := range result.Errors() {
			if _, ok := p.(*ParseWarning); !ok {
				allWarnings = false
			}
		}
		if allWarnings {
			self.Reporter().Report(NewWarningsDuringParsing(result.Errors()))
			result.InitProperties()
			return NewSucc(result)
		}
		return NewFail(rt.Up[AbstractError](result.Errors()))
	}
	return NewFail(self.Plugins().Errors())
}

// DoParsing is override def doParsing(input: String): Result[PProgram].
func (b *SilFrontendBase) DoParsing(input string) DefaultFrontend_Result {
	return b.Self().(SilFrontend).ParsingInner(input, true)
}

// DoSemanticAnalysis is override def doSemanticAnalysis(input: PProgram): Result[PProgram].
func (b *SilFrontendBase) DoSemanticAnalysis(input any) DefaultFrontend_Result {
    if b.fp_!=nil&&b.fp_.sourceParserMode{return b.sourceSemanticAnalysis(rt.As[*PProgram](input))}
	self := b.Self().(SilFrontend)
	res := self.Plugins().BeforeResolve(rt.As[*PProgram](input))
	if inputPlugin, ok := res.Unpack(); ok {
		r := NewResolver(inputPlugin)
		FrontendStateCache.SetResolver(r)
		FrontendStateCache.SetPprogram(inputPlugin)
		cfg := self.Config()
		respectPrePerm := true
		if cfg != nil {
			respectPrePerm = !cfg.RespectFunctionPrePermAmounts().Apply()
		}
		analysisResult := r.Run(respectPrePerm)
		var warnings []*TypecheckerWarning
		for _, m := range FastMessaging.Sortmessages(r.Messages()) {
			if !m.Error() {
				warnings = append(warnings, NewTypecheckerWarning(m.Label(), m.Pos()))
			}
		}
		if len(warnings) > 0 {
			self.Reporter().Report(NewWarningsDuringTypechecking(warnings))
		}
		if modifiedInput, ok := analysisResult.Unpack(); ok {
			return NewSucc(modifiedInput)
		}
		var errors []AbstractError
		for _, m := range FastMessaging.Sortmessages(r.Messages()) {
			if m.Error() {
				errors = append(errors, NewTypecheckerError(m.Label(), m.Pos()))
			}
		}
		return NewFail(errors)
	}
	return NewFail(self.Plugins().Errors())
}

// AttachDependencyAnalysisInfo is the protected def attachDependencyAnalysisInfo: Boolean = false.
func (*SilFrontendBase) AttachDependencyAnalysisInfo() bool { return false }

// DoTranslation is override def doTranslation(input: PProgram): Result[Program].
func (b *SilFrontendBase) DoTranslation(input any) DefaultFrontend_Result {
    if b.fp_!=nil&&b.fp_.sourceParserMode{return b.sourceTranslation(rt.As[*PProgram](input))}
	self := b.Self().(SilFrontend)
	res := self.Plugins().BeforeTranslate(rt.As[*PProgram](input))
	if modifiedInputPlugin, ok := res.Unpack(); ok {
		translator := NewTranslator(modifiedInputPlugin, self.AttachDependencyAnalysisInfo())
		FrontendStateCache.SetTranslator(translator)
		if program, ok := translator.Translate().Unpack(); ok {
			return NewSucc(program)
		}
		// then there are translation messages
		var errors []AbstractError
		for _, m := range FastMessaging.Sortmessages(Consistency.Messages()) {
			errors = append(errors, NewTypecheckerError(m.Label(), m.Pos()))
		}
		return NewFail(errors)
	}
	return NewFail(self.Plugins().Errors())
}

// DoConsistencyCheck is def doConsistencyCheck(input: Program): Result[Program].
func (b *SilFrontendBase) DoConsistencyCheck(input *Program) DefaultFrontend_Result {
    if b.fp_!=nil&&b.fp_.sourceParserMode{return b.sourceConsistencyCheck(input)}
	self := b.Self().(SilFrontend)
	if cfg := self.Config(); cfg != nil {
		Consistency.SetFunctionPreconditionLegacyMode(cfg.RespectFunctionPrePermAmounts().Apply())
	}
	errors := input.CheckTransitively()
	if fmtOpt := self.BackendTypeFormat(); fmtOpt.IsDefined() {
		errors = rt.Append(errors, Consistency.CheckBackendTypes(input, fmtOpt.Get())...)
	}
	if len(errors) == 0 {
		return NewSucc(input)
	}
	return NewFail(rt.Up[AbstractError](errors))
}
